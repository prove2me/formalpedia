-- Prove2me | Theorems.hex_ba.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_scaled_eq_zero_dfb0a5f29d81
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_scaled_eq_zero_dfb0a5f29d81
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:36.888811+00:00
-- url     : https://prove2.me/theorems/bac042dd-9b02-5c3a-bc27-b3b671a57a2a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval scaled eq zero dfb0a5f29d81: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval scaled eq zero df
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval scaled eq zero dfb0a5f29d81 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval scaled eq zero dfb0a5f29d81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L134-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L134-L178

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_scaled_eq_zero_dfb0a5f29d81 (hF : IsProjFrame x e) {F : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))))}
    (hF' : F ∈ graphP x e) :
    aeval (fun v : Σ k, Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))) k =>
      algebraMap G.Φ' (RatFunc G.Φ') (G.x' v) *
        Sum.elim (fun _ => (algebraMap G.Φ' (RatFunc G.Φ') (G.x' (aV D (e 0).2)))⁻¹ * RatFunc.X)
          (fun _ => 1) v.1) F = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameFibrePt».«aeval_scaled_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_scaled_eq_zero_dfb0a5f29d81
