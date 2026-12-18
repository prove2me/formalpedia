-- Prove2me | Theorems.hex_86.hex_c8.Thm_GlobalTheory_UPel_HT_PTors_hasLev_top
-- name    : GlobalTheory.UPel.HT.PTors.hasLev_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:30:58.582471+00:00
-- url     : https://prove2.me/theorems/86c8112f-e1bc-5b51-bbdc-bc7c1694a0a6
-- title:
--   PTors: has Lev top
-- statement:
--   The PTors construction uses the has Lev top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFirstFromResolutionAndGaga.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFirstFromResolutionAndGaga.lean#L30-L31

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMoritaLatticeQuotientTorsion
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalResidueTensorInjective
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField
import Definitions.hex_d9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosed
import Definitions.hex_a4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishAtPlaces
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpec
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertible
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_08.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFirstFromResolutionAndGaga
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.PTors
variable {A : Type} [CommRing A] {O : Type} [Ring O] [Algebra A O] {L M : Type} [AddCommGroup L] [AddCommGroup M]
  [Module O L] [Module O M] [Module A L] [Module A M] [IsScalarTower A O L] [IsScalarTower A O M]
omit [Algebra A O] [IsScalarTower A O L] [IsScalarTower A O M]

theorem GlobalTheory.UPel.HT.PTors.hasLev_top : HasLev O L M (⊤ : Ideal A) := by sorry
