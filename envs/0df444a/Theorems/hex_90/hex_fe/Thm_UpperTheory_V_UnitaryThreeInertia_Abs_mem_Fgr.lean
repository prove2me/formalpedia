-- Prove2me | Theorems.hex_90.hex_fe.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_mem_Fgr
-- name    : UpperTheory.V.UnitaryThreeInertia.Abs.mem_Fgr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:49.441332+00:00
-- url     : https://prove2.me/theorems/90fec187-81d4-5010-a45c-3b361888db80
-- title:
--   Abs: mem Fgr
-- statement:
--   The Abs construction uses the mem Fgr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsDefs.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsDefs.lean#L35-L36

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Abs
variable (O : Type) [CommRing O] {σ : Type} [Fintype σ] (wt : σ → ℤ)
variable {O wt}

theorem UpperTheory.V.UnitaryThreeInertia.Abs.mem_Fgr {j : ℤ} {f : FA O wt} : f ∈ Fgr O wt j ↔ ser f ∈ wtPart O wt j := by sorry
