-- Prove2me | Theorems.hex_75.hex_db.Thm_GlobalTheory_VB_exists_retraction_of_isUnit
-- name    : GlobalTheory.VB.exists_retraction_of_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:08:14.178427+00:00
-- url     : https://prove2.me/theorems/75db3da7-20b9-5225-b9bb-dcb6250b6f23
-- title:
--   VB: exists retraction of is Unit
-- statement:
--   The VB construction uses the exists retraction of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneSubbundleSplitAtPoints.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneSubbundleSplitAtPoints.lean#L36-L42

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_14.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPoints
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.QCoh
open GlobalTheory GlobalTheory.VB

theorem GlobalTheory.VB.exists_retraction_of_isUnit {R P M : Type} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (g : Module.Basis (Fin 1) R P) (f : P →ₗ[R] M) (l : M →ₗ[R] R)
    (h : IsUnit (l (f (g 0)))) : ∃ ρ : M →ₗ[R] P, ρ ∘ₗ f = LinearMap.id := by sorry
