-- Prove2me | Theorems.hex_4c.hex_54.Thm_GlobalTheory_T_shintaniLift_charpoly_rootPowerSum_eq_norm
-- name    : GlobalTheory.T.shintaniLift_charpoly_rootPowerSum_eq_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:39.652219+00:00
-- url     : https://prove2.me/theorems/4c5433cb-0bce-5809-8194-e0959a061a3a
-- title:
--   T: shintani Lift charpoly root Power Sum eq norm
-- statement:
--   The T construction uses the shintani Lift charpoly root Power Sum eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftCharpolyRootPowerSumEqNormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftCharpolyRootPowerSumEqNormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_30.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftCharpolyRootPowerSumEqNorm
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_91.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftCharpolyRootPowerSumEqNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.shintaniLift_charpoly_rootPowerSum_eq_norm : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure F') (θ : AlgebraicClosure F' →* ℂ) (k n : ℕ) (δ : GL (Fin n) F'), shLift s (chG (rootSum (pullθ ι θ) k) n) δ = chG (rootSum θ k) n (nrm s δ) := by sorry
