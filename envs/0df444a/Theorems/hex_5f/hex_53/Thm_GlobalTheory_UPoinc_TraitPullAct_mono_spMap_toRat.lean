-- Prove2me | Theorems.hex_5f.hex_53.Thm_GlobalTheory_UPoinc_TraitPullAct_mono_spMap_toRat
-- name    : GlobalTheory.UPoinc.TraitPullAct.mono_spMap_toRat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:03:26.832355+00:00
-- url     : https://prove2.me/theorems/5f53a830-a744-5434-b228-43b60515807f
-- title:
--   Trait Pull Act: mono sp Map to Rat
-- statement:
--   The Trait Pull Act construction uses the mono sp Map to Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryTraitPullbackThetaSystem.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryTraitPullbackThetaSystem.lean#L14-L22

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_94.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ActCommOfClosure
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_c6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitPullbackThetaSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.TraitPullAct

theorem GlobalTheory.UPoinc.TraitPullAct.mono_spMap_toRat {o Ω F : Type} [CommRing o] [Field Ω] [Algebra o Ω] [Field F] [CharZero F] (R : Subalgebra o Ω)
    (s : Sp (ratHull R) ⟶ Sp F) : Mono (spMap (toRat R)) := by sorry
