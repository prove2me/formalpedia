-- Prove2me | Theorems.hex_d8.hex_3a.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_exists_toA
-- name    : UpperTheory.V.UnitaryThreeInertia.Abs.exists_toA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:25:31.658776+00:00
-- url     : https://prove2.me/theorems/d83ad5a2-bd5a-55ae-9b68-4ca8f33addd6
-- title:
--   Abs: exists to A
-- statement:
--   The Abs construction uses the exists to A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsDefs.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsDefs.lean#L64-L66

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
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (W : WPres O ℤ R)

theorem UpperTheory.V.UnitaryThreeInertia.Abs.exists_toA {j : ℤ} {y : R} (hy : y ∈ W.part j) : ∃ f ∈ Fgr O W.wt j, toA W f = ⟨y, W.part_le_A hy⟩ := by sorry
