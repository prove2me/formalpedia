-- Prove2me | Theorems.hex_be.hex_45.Thm_UpperTheory_relativeCohomology_isTotalModel_of_image
-- name    : UpperTheory.relativeCohomology_isTotalModel_of_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:13.871509+00:00
-- url     : https://prove2.me/theorems/be459dcd-c352-57f0-b837-d4d55f88517c
-- title:
--   Upper Theory: relative Cohomology is Total Model of image
-- statement:
--   The Upper Theory construction uses the relative Cohomology is Total Model of image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RelativeCohomologyIsTotalModelOfImage.lean#L102-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RelativeCohomologyIsTotalModelOfImage.lean#L102-L181

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_dd.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexTotalRepresentsVanishingCoch
import Definitions.hex_60.hex_ba.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_DoubleMappingCylinderCochainExtension
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_89.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCohomologyIsTotalModelOfImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
open UpperTheory.VanishingEvaluation

theorem UpperTheory.relativeCohomology_isTotalModel_of_image :
    ∀ (q : ℕ) (P : Arrow Spc) (i m n N : ℤ), n + m = N → TModel (famDC (Sub.img P.hom) (res _ (tw q i)) m) n (fun x (c : Hs q P N i) => SRel (N := N) x c.1) := by sorry
