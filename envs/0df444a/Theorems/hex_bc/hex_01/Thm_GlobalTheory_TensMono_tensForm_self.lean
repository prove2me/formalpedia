-- Prove2me | Theorems.hex_bc.hex_01.Thm_GlobalTheory_TensMono_tensForm_self
-- name    : GlobalTheory.TensMono.tensForm_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:40:11.278865+00:00
-- url     : https://prove2.me/theorems/bc0155a0-a53e-5380-b40b-df6cca5704fb
-- title:
--   Tens Mono: tens Form self
-- statement:
--   The Tens Mono construction uses the tens Form self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedDegenerationTensorPowerMonomial.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedDegenerationTensorPowerMonomial.lean#L39-L47

import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_fd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitTauCoordinateAddNsmulFirstVariable
import Definitions.hex_4b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefiningDegenerationDataTauCoordinateUnit
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosSemidefOfIntFormStatement
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumHadamardPosDefPosSemidefStatement
import Definitions.hex_cc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationPsiCoordEqUnitMulProdStatement
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedDegenerationTensorPowerMonomial
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam
noncomputable section
open GlobalTheory GlobalTheory.TensMono

theorem GlobalTheory.TensMono.tensForm_self {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ)
    (xe : Y ≃+ (Fin r → X)) (b : LinearMap.BilinForm ℤ X) (hb : ∀ y z, b y z = b z y) (y : Y) :
    tensForm (W + W.transpose) xe b y y = 2 * ∑ i, ∑ j, W i j * b (xe y i) (xe y j) := by sorry
