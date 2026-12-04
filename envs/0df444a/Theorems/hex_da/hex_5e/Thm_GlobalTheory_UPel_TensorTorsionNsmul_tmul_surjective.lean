-- Prove2me | Theorems.hex_da.hex_5e.Thm_GlobalTheory_UPel_TensorTorsionNsmul_tmul_surjective
-- name    : GlobalTheory.UPel.TensorTorsionNsmul.tmul_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:24.440697+00:00
-- url     : https://prove2.me/theorems/da5e8103-7de0-5ce5-80eb-af7398e3cce5
-- title:
--   Tensor Torsion Nsmul: tmul surjective
-- statement:
--   The Tensor Torsion Nsmul construction uses the tmul surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelOnFibreUniqueTwist.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelOnFibreUniqueTwist.lean#L20-L30

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_4c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorModuliWithSymplecticLevelRepresentab
import Definitions.hex_3d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLevelFamily
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_3b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelOnFibreUniqueTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.TensorTorsionNsmul
open scoped TensorProduct
variable {L : Type} [AddCommGroup L]

theorem GlobalTheory.UPel.TensorTorsionNsmul.tmul_surjective (n : ℕ) (x : ZMod n ⊗[ℤ] L) : ∃ a : L, (1 : ZMod n) ⊗ₜ[ℤ] a = x := by sorry
