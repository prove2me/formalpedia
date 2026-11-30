-- Prove2me | Theorems.hex_9a.hex_16.Thm_P2M_GlobalTheory_UPel_HT_LieLin_LieAlgebraMultiplication_spMap_comp__625a1fdc34bc
-- name    : P2M_GlobalTheory_UPel_HT_LieLin_LieAlgebraMultiplication_spMap_comp__625a1fdc34bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T23:03:30.868059+00:00
-- url     : https://prove2.me/theorems/9a161ff0-ee79-51fd-8797-702572e886b8
-- title:
--   P2 M Global Theory UPel HT Lie Lin Lie Algebra Multiplication sp Map comp  625a1fdc34bc: P2 M Global Theory UPel HT Lie Lin Lie Algebra Multiplication sp Map comp  625a1fdc34bc
-- statement:
--   The P2 M Global Theory UPel HT Lie Lin Lie Algebra Multiplication sp Map comp  625a1fdc34bc construction uses the P2 M Global Theory UPel HT Lie Lin Lie Algebra Multiplication sp Map comp  625a1fdc34bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieMultIffFinrankSimultaneousEigenSubmodule.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieMultIffFinrankSimultaneousEigenSubmodule.lean#L14-L17

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_0e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultIffFinrankSimultaneousEigenSubmodule
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.LieAlgebraMultiplication
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {k : Type} [Field k] (t : Sp k ⟶ S)

theorem P2M_GlobalTheory_UPel_HT_LieLin_LieAlgebraMultiplication_spMap_comp__625a1fdc34bc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : C →+* A) :
    spMap f ≫ spMap g = spMap (f.comp g) := by sorry

alias «GlobalTheory».«UPel».«HT».«LieLin».«LieAlgebraMultiplication».«spMap_comp'» := P2M_GlobalTheory_UPel_HT_LieLin_LieAlgebraMultiplication_spMap_comp__625a1fdc34bc
