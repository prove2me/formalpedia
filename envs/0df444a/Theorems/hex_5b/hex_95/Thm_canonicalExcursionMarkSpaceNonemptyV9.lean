-- Prove2me | Theorems.hex_5b.hex_95.Thm_canonicalExcursionMarkSpaceNonemptyV9
-- name    : canonicalExcursionMarkSpaceNonemptyV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:11:30.907341+00:00
-- url     : https://prove2.me/theorems/5b95f01c-3058-5b80-b346-32239acfbd01
-- title:
--   The canonical excursion mark space is nonempty
-- statement:
--   There is a valid finite excursion mark, so the canonical mark space is nonempty.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Definitions.hex_4f.hex_4c.Def_SimpleExcursionConfiguration
import Definitions.hex_96.hex_40.Def_TerminalConsistency
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
open MeasureTheory Filter Kyprianou.Ch06 Set
open scoped NNReal ENNReal
set_option autoImplicit false

private noncomputable def sampleFiniteExcursionMarkV8 : ExcursionMarkV2 := by
  let f : NNReal → ℝ := fun r => if r < 1 then -1 else 0
  let d : ENNReal := ⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < 1},
    ENNReal.ofReal (-f r.1)
  refine ⟨(f,1,d,some 0), ?_⟩
  change 0 < (1 : WithTop NNReal) ∧
    (∀ r : NNReal, 0 < r → (r : WithTop NNReal) < 1 → f r < 0) ∧
    (∀ r : NNReal, ContinuousWithinAt f (Ici r) r) ∧
    (∀ r : NNReal, 0 < r → ∃ y, Tendsto f (nhdsWithin r (Iio r)) (nhds y)) ∧
    d = _ ∧ _
  refine ⟨by exact WithTop.coe_lt_coe.mpr (show (0 : NNReal) < 1 by norm_num), ?_, ?_, ?_, rfl, ?_⟩
  · intro r _ hr
    have hh : r < 1 := WithTop.coe_lt_coe.mp hr
    simp [f,hh]
  · intro r
    by_cases hr : r < 1
    · have hx : ∀ᶠ u : NNReal in nhdsWithin r (Ici r), f u = -1 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with u hu
        exact if_pos hu
      have ht : Tendsto f (nhdsWithin r (Ici r)) (nhds (-1 : ℝ)) :=
        tendsto_const_nhds.congr' (hx.mono (fun _ he => he.symm))
      simpa only [ContinuousWithinAt, f, if_pos hr] using ht
    · have hx : ∀ᶠ u : NNReal in nhdsWithin r (Ici r), f u = 0 := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact if_neg (not_lt_of_ge ((le_of_not_gt hr).trans hu))
      have ht : Tendsto f (nhdsWithin r (Ici r)) (nhds (0 : ℝ)) :=
        tendsto_const_nhds.congr' (hx.mono (fun _ he => he.symm))
      simpa only [ContinuousWithinAt, f, if_neg hr] using ht
  · intro r _
    by_cases hr : r ≤ 1
    · refine ⟨-1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (if_pos (hu.trans_le hr)).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge hr))] with u hu
      exact (if_neg (not_lt_of_ge hu.le)).symm
  · change (if (1 : WithTop NNReal) = ⊤ then _ else _) 
    simp only [WithTop.one_ne_top, if_false, WithTop.untopD_one]
    have hf : f 1 = 0 := if_neg (lt_irrefl 1)
    refine ⟨by simp [hf], by simp [hf] <;> rfl, ?_⟩
    intro r hr
    rw [hf]
    exact if_neg (not_lt_of_ge hr)

theorem canonicalExcursionMarkSpaceNonemptyV9 : Nonempty ExcursionMarkV2 := by sorry
