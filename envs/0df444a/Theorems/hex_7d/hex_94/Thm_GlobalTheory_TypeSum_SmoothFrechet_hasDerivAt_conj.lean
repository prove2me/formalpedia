-- Prove2me | Theorems.hex_7d.hex_94.Thm_GlobalTheory_TypeSum_SmoothFrechet_hasDerivAt_conj
-- name    : GlobalTheory.TypeSum.SmoothFrechet.hasDerivAt_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:31:27.90809+00:00
-- url     : https://prove2.me/theorems/7d948cbc-e5b7-59a4-a225-2f6f72d3d4bc
-- title:
--   Smooth Frechet: has Deriv At conj
-- statement:
--   The Smooth Frechet construction uses the has Deriv At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothVectorsModerateGrowthSmoothFrechetRep.lean#L210-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothVectorsModerateGrowthSmoothFrechetRep.lean#L210-L224

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}

theorem GlobalTheory.TypeSum.SmoothFrechet.hasDerivAt_conj (f : Mx n →ₗ[ℝ] ℝ) (X Y : Mx n) :
    HasDerivAt (fun t : ℝ => f ((NormedSpace.exp (t • X))⁻¹ * Y * NormedSpace.exp (t • X))) (f (Y * X - X * Y)) 0 := by sorry
