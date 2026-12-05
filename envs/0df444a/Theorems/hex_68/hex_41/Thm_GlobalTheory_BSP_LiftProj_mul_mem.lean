-- Prove2me | Theorems.hex_68.hex_41.Thm_GlobalTheory_BSP_LiftProj_mul_mem
-- name    : GlobalTheory.BSP.LiftProj.mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:57:18.332638+00:00
-- url     : https://prove2.me/theorems/684165af-3d25-5b90-810f-df6292a01a8d
-- title:
--   Lift Proj: mul mem
-- statement:
--   The Lift Proj construction uses the mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteProjectiveLiftOfIsAdicComplete.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteProjectiveLiftOfIsAdicComplete.lean#L11-L14

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_76.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProjectiveLiftOfIsAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Prism
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LiftProj
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.BSP.LiftProj.mul_mem {I J : Ideal A} {x y : Matrix n n A} (hx : ∀ i j, x i j ∈ I) (hy : ∀ i j, y i j ∈ J)
    (i j : n) : (x * y) i j ∈ I * J := by sorry
