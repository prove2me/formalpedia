-- Prove2me | Theorems.hex_4a.hex_e1.Thm_GlobalTheory_CompanionTheory_RigDesc_mul_mid
-- name    : GlobalTheory.CompanionTheory.RigDesc.mul_mid
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:27:52.8479+00:00
-- url     : https://prove2.me/theorems/4ae141a2-25d2-5f1a-a97a-4f77928e23ca
-- title:
--   Rig Desc: mul mid
-- statement:
--   The Rig Desc construction uses the mul mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/RigDescent.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/RigDescent.lean#L19-L20

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_00.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineBundleTrivialAfterFlatCoverStatement
import Definitions.hex_5f.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeneratorDescentUnitExistsStatement
import Definitions.hex_62.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CocycleDefinesDescendedLineBundleStatement
import Definitions.hex_95.hex_e1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeneratorCompatibilityCompositePullbackStatement
import Definitions.hex_9f.hex_41.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SeesawTrivialityAbelianSchemeStatement
import Definitions.hex_4c.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlatCoverBaseChangeProductStatement
import Definitions.hex_73.hex_99.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TheoremOfCubeGeneratorExistsStatement
import Definitions.hex_b2.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_RigDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RigDesc

theorem GlobalTheory.CompanionTheory.RigDesc.mul_mid {G : Type*} [CommGroup G] (x y z p q : G) : x * (p * q) * z⁻¹ = (x * p * y⁻¹) * (y * q * z⁻¹) := by sorry
