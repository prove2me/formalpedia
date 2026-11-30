-- Prove2me | Theorems.hex_83.hex_42.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_mkF_mem
-- name    : UpperTheory.V.UnitaryThreeInertia.Abs.mkF_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:49.743629+00:00
-- url     : https://prove2.me/theorems/83424fce-2608-5264-be80-8e4b32ffb94d
-- title:
--   Abs: mk F mem
-- statement:
--   The Abs construction uses the mk F mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsDefs.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsDefs.lean#L41-L41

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

theorem UpperTheory.V.UnitaryThreeInertia.Abs.mkF_mem {j : ℤ} (f : MvPowerSeries σ O) (hf : f ∈ wtPart O wt j) : mkF f hf ∈ Fgr O wt j := by sorry
