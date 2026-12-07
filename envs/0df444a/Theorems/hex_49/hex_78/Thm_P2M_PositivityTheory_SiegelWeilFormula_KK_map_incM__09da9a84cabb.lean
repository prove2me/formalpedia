-- Prove2me | Theorems.hex_49.hex_78.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_map_incM__09da9a84cabb
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_map_incM__09da9a84cabb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:43:49.217895+00:00
-- url     : https://prove2.me/theorems/4978becf-3fcf-5e6f-afcf-f0e57a46d850
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK map inc M  09da9a84cabb: P2 M Positivity Theory Siegel Weil Formula KK map inc M  09da9a84cabb
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK map inc M  09da9a84cabb construction uses the P2 M Positivity Theory Siegel Weil Formula KK map inc M  09da9a84cabb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CommuteOfUnitaryConjugate.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CommuteOfUnitaryConjugate.lean#L22-L25

import Definitions.hex_a4.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_KFinOfMem
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_map_incM__09da9a84cabb {w : InfinitePlace F} (τ : EmbOver E w) {ι ι' : Type} (J : Matrix ι ι' E) :
    (incM F J).map (piInf τ) = J.map τ.1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«map_incM'» := P2M_PositivityTheory_SiegelWeilFormula_KK_map_incM__09da9a84cabb
