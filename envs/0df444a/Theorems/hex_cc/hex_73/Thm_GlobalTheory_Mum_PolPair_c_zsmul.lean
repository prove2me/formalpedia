-- Prove2me | Theorems.hex_cc.hex_73.Thm_GlobalTheory_Mum_PolPair_c_zsmul
-- name    : GlobalTheory.Mum.PolPair.c_zsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:54:43.31024+00:00
-- url     : https://prove2.me/theorems/cc736805-2bae-5bb6-8145-fb9050edf635
-- title:
--   Pol Pair: c zsmul
-- statement:
--   The Pol Pair construction uses the c zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordIsoPeriodsFactorTensorPolarised.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordIsoPeriodsFactorTensorPolarised.lean#L99-L100

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgIdemBinv
import Definitions.hex_59.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamPtsPull
import Definitions.hex_c8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinCombPullbackTransportIsoWithValues
import Definitions.hex_61.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoCompLinCombGenerator
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeStepGeneratorTensorPowerPairs
import Definitions.hex_e1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaValueProductFormulaDegeneration
import Definitions.hex_97.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoGluedFromLinCombPullback
import Definitions.hex_52.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordIsoPeriodsFactorTensorPolarised
import Theorems.hex_fd.hex_0f.Thm_GlobalTheory_TensPair_c_zsmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PolPair
variable {R : Type} [CommRing R] [IsDomain R] (Q : Data R)

theorem GlobalTheory.Mum.PolPair.c_zsmul (n : ℤ) (b : Q.X) : Q.c (n • b) = Q.c b ^ n := by sorry
