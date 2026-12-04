-- Prove2me | Theorems.hex_79.hex_90.Thm_GlobalTheory_CompanionTheory_RestT_adjoint_intertwine
-- name    : GlobalTheory.CompanionTheory.RestT.adjoint_intertwine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:23:44.090502+00:00
-- url     : https://prove2.me/theorems/799011c2-18d0-567d-8b71-8f230d3011c2
-- title:
--   Rest T: adjoint intertwine
-- statement:
--   The Rest T construction uses the adjoint intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L68-L75

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}

theorem GlobalTheory.CompanionTheory.RestT.adjoint_intertwine [CompleteSpace H] (hδ : IsIrrUnitary δ) (hρ : IsUnitaryRep ρ) {T : X →L[ℂ] H}
    (hT : T ∈ homIn δ ρ ⊤) (g : G) (v : H) :
    have := hδ.complete
    ContinuousLinearMap.adjoint T (ρ g v) = δ g (ContinuousLinearMap.adjoint T v) := by sorry
