-- Prove2me | Theorems.hex_c3.hex_55.Thm_UpperTheory_V_Loc_algebraMap_cycA
-- name    : UpperTheory.V.Loc.algebraMap_cycA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:16:36.579057+00:00
-- url     : https://prove2.me/theorems/c3557f4b-e9d9-5c3a-a483-cb133d76f170
-- title:
--   Loc: algebra Map cyc A
-- statement:
--   The Loc construction uses the algebra Map cyc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L246-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L246-L251

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {l : ℕ} [Fact l.Prime]
variable {E : Type} [Field E] [Algebra ℚ_[l] E] [Algebra ℤ_[l] E]
variable {B : Type} [CommRing B] [Algebra E B] [TopologicalSpace B]
omit [TopologicalSpace B]

theorem UpperTheory.V.Loc.algebraMap_cycA [Algebra ℚ_[l] B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] E]
    [IsScalarTower ℚ_[l] E B] (g : GQ l) : Units.map (algebraMap E B : E →* B) (cycA l l E g) = cycA l l B g := by sorry
