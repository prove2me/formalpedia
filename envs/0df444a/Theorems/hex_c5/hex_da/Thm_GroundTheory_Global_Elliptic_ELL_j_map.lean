-- Prove2me | Theorems.hex_c5.hex_da.Thm_GroundTheory_Global_Elliptic_ELL_j_map
-- name    : GroundTheory.Global.Elliptic.ELL.j_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:23:45.354924+00:00
-- url     : https://prove2.me/theorems/c5da7ce6-6b7f-55fc-a087-575a5c4d829f
-- title:
--   ELL: j map
-- statement:
--   The ELL construction uses the j map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Algebraicity.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Algebraicity.lean#L75-L78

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

theorem GroundTheory.Global.Elliptic.ELL.j_map (σ : ℂ ≃+* ℂ) (x : ELL K) : ELL.j (ELL.map σ x) = σ (ELL.j x) := by sorry
