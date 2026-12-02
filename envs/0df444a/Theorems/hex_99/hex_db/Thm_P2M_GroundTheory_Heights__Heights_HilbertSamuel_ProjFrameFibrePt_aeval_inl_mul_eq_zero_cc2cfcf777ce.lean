-- Prove2me | Theorems.hex_99.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_mul_eq_zero_cc2cfcf777ce
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_mul_eq_zero_cc2cfcf777ce
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:52:04.055628+00:00
-- url     : https://prove2.me/theorems/99db983a-d4e4-5fc2-b460-297b1a52f537
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval inl mul eq zero cc2cfcf777ce: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval inl mul eq zero
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval inl mul eq zero cc2cfcf777ce construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval inl mul eq zero cc2cfcf777ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L61-L69

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω}
  {e : Fin (D + 1) → Ix κ}
variable (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) (graphP x e))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_mul_eq_zero_cc2cfcf777ce {f : MRing (GlobalTheory κ)} (hf : f ∈ coordIdeal ℤ x) {R : Type*} [CommRing R]
    (φ : G.Φ' →+* R) (s : R) : aeval (fun p : Ix κ => φ (G.x' (aV D p.2)) * s) f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameFibrePt».«aeval_inl_mul_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_mul_eq_zero_cc2cfcf777ce
