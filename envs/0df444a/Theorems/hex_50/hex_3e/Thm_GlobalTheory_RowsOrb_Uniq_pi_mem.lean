-- Prove2me | Theorems.hex_50.hex_3e.Thm_GlobalTheory_RowsOrb_Uniq_pi_mem
-- name    : GlobalTheory.RowsOrb.Uniq.pi_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:51:35.410422+00:00
-- url     : https://prove2.me/theorems/503e0049-f765-56b6-969a-f252418c25b4
-- title:
--   Uniq: pi mem
-- statement:
--   The Uniq construction uses the pi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L91-L97

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ}

theorem GlobalTheory.RowsOrb.Uniq.pi_mem {e f : Fin r → V} (hee : ∀ a b, h (e a) (e b) = 0) (hff : ∀ a b, h (f a) (f b) = 0)
    (hd : ∀ a b, h (e a) (f b) = if a = b then 1 else 0)
    (hd' : ∀ a b, h (f a) (e b) = if a = b then 1 else 0) (v : V) (b : Fin r) :
    h (e b) (pi h e f v) = 0 ∧ h (f b) (pi h e f v) = 0 := by sorry
