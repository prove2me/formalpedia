-- Prove2me | Theorems.hex_9e.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inr_0635726e7f7d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inr_0635726e7f7d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:13.078001+00:00
-- url     : https://prove2.me/theorems/9ed712a7-2305-5c62-971d-cf103f431918
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt graph Map inr 0635726e7f7d: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt graph Map inr 0635726e7f7d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt graph Map inr 0635726e7f7d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt graph Map inr 0635726e7f7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L40-L42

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inr_0635726e7f7d (P : Ideal (MRing (GlobalTheory κ))) (g : (Σ k, GlobalTheory (Fin (D + 1)) k) → MRing (GlobalTheory κ))
    (k : Fin (D + 1)) : graphMap P g (X (bV κ k)) = C (Ideal.Quotient.mk P (g ⟨(), k⟩)) * X () := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameFibrePt».«graphMap_inr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inr_0635726e7f7d
