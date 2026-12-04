-- Prove2me | Theorems.hex_79.hex_bd.Thm_GroundTheory_Global_Elliptic_ELL_map_mul
-- name    : GroundTheory.Global.Elliptic.ELL.map_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:18:06.411808+00:00
-- url     : https://prove2.me/theorems/79bd4002-f17b-5cb5-9883-ec2ef640792b
-- title:
--   ELL: map mul
-- statement:
--   The ELL construction uses the map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Algebraicity.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Algebraicity.lean#L45-L50

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.Elliptic.ELL.map_mul (σ τ : ℂ ≃+* ℂ) (x : ELL K) : ELL.map (σ * τ) x = ELL.map σ (ELL.map τ x) := by sorry
