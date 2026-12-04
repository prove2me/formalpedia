-- Prove2me | Theorems.hex_bb.hex_65.Thm_P2M_Bridge_TateSpanAlt_main__60277da4d727
-- name    : P2M_Bridge_TateSpanAlt_main__60277da4d727
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:31.489741+00:00
-- url     : https://prove2.me/theorems/bb6508cb-0afc-5625-b1e0-01e8b1c754c4
-- title:
--   P2 M Bridge Tate Span Alt main  60277da4d727: P2 M Bridge Tate Span Alt main  60277da4d727
-- statement:
--   The P2 M Bridge Tate Span Alt main  60277da4d727 construction uses the P2 M Bridge Tate Span Alt main  60277da4d727 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L130-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L130-L139

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt
open Reformulated.AutPerF Formalism
open scoped Formalism.Per

theorem P2M_Bridge_TateSpanAlt_main__60277da4d727 (l : ℕ) [Fact l.Prime] {B L : Type*} [CommRing B] [Field L]
    (e : B ≃+* Per.BdR l) (Fil : ℤ → B → Prop)
    (hF : ∀ a x, Fil a x ↔ e x ∈ Per.FilD l a) (t : B) (h1 : Fil 1 t) (h2 : ¬ Fil 2 t)
    (ι : L →+* B) (hι : ∀ x, Fil 0 (ι x)) :
    ∃ ev : PowerSeries L →+* B,
      (∀ f (M : ℕ), Fil M (ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * t ^ k)) ∧
      (∀ f (M : ℕ), Fil M (ev f) ↔ (PowerSeries.X : PowerSeries L) ^ M ∣ f) ∧ IsUnit t ∧
      (∀ (a : ℤ) (b : B), Fil (a + 1) (t * b) ↔ Fil a b) ∧ ∀ b, (∀ a, Fil a b) → b = 0 := by sorry

alias «Bridge».«TateSpanAlt».«main'» := P2M_Bridge_TateSpanAlt_main__60277da4d727
