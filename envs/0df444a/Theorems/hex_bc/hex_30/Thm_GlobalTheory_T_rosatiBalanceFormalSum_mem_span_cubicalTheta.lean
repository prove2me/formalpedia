-- Prove2me | Theorems.hex_bc.hex_30.Thm_GlobalTheory_T_rosatiBalanceFormalSum_mem_span_cubicalTheta
-- name    : GlobalTheory.T.rosatiBalanceFormalSum_mem_span_cubicalTheta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:24:40.848605+00:00
-- url     : https://prove2.me/theorems/bc304096-802f-5aba-88c8-ba10878aede0
-- title:
--   T: rosati Balance Formal Sum mem span cubical Theta
-- statement:
--   The T construction uses the rosati Balance Formal Sum mem span cubical Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiBalanceFormalSumMemSpanCubicalThetaStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiBalanceFormalSumMemSpanCubicalThetaStatement.lean#L11-L12

import Mathlib
import Definitions.hex_57.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumMemSpanCubicalTheta
import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_f4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumMemSpanCubicalThetaStatement
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rosatiBalanceFormalSum_mem_span_cubicalTheta : ∀ {r : ℕ} (W A A' : Matrix (Fin r) (Fin r) ℤ), A.transpose * (W + W.transpose) = (W + W.transpose) * A' → GlobalTheory.TensBal.sig W A A' ∈ Submodule.span ℤ (Set.range fun p : GlobalTheory.TensBal.Vec r × GlobalTheory.TensBal.Vec r × GlobalTheory.TensBal.Vec r => GlobalTheory.TensBal.theta p.1 p.2.1 p.2.2) := by sorry
