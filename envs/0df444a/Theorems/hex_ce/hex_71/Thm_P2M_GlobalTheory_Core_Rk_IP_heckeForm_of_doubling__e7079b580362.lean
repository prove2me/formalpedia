-- Prove2me | Theorems.hex_ce.hex_71.Thm_P2M_GlobalTheory_Core_Rk_IP_heckeForm_of_doubling__e7079b580362
-- name    : P2M_GlobalTheory_Core_Rk_IP_heckeForm_of_doubling__e7079b580362
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:51:22.545927+00:00
-- url     : https://prove2.me/theorems/ce71bdaa-9568-56ca-b0ba-8dc7f3fa1580
-- title:
--   P2 M Global Theory Core Rk IP hecke Form of doubling  e7079b580362: P2 M Global Theory Core Rk IP hecke Form of doubling  e7079b580362
-- statement:
--   The P2 M Global Theory Core Rk IP hecke Form of doubling  e7079b580362 construction uses the P2 M Global Theory Core Rk IP hecke Form of doubling  e7079b580362 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/HeckeFormOfDoubling.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/HeckeFormOfDoubling.lean#L16-L25

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_cd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeFormOfDoubling
import Definitions.hex_c6.hex_61.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GlobalFormOfSiegelWeil
import Definitions.hex_ee.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeFormOfDoublingStatement
import Definitions.hex_c1.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_HeckeFormOfDoubling
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IP

theorem P2M_GlobalTheory_Core_Rk_IP_heckeForm_of_doubling__e7079b580362 : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.CuspRapidDecay →
    GlobalTheory.Published.WeilSiegelFormulaUnitary → GlobalTheory.Published.SiegelWeilUnitaryConvergent → _root_.GlobalTheory.Published.DoublingMethodLocalZetaIntegrals →
    GlobalTheory.Published.UnramifiedDoublingGL → ∀ D : D7, HeckeForm D := by sorry

alias «GlobalTheory».«Core».«Rk».«IP».«heckeForm_of_doubling'» := P2M_GlobalTheory_Core_Rk_IP_heckeForm_of_doubling__e7079b580362
