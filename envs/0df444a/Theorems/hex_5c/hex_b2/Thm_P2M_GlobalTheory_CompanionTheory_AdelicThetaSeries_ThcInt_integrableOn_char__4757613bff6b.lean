-- Prove2me | Theorems.hex_5c.hex_b2.Thm_P2M_GlobalTheory_CompanionTheory_AdelicThetaSeries_ThcInt_integrableOn_char__4757613bff6b
-- name    : P2M_GlobalTheory_CompanionTheory_AdelicThetaSeries_ThcInt_integrableOn_char__4757613bff6b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:37.173981+00:00
-- url     : https://prove2.me/theorems/5cb2884d-b47a-534d-be15-94b51523b129
-- title:
--   P2 M Global Theory Companion Theory Adelic Theta Series Thc Int integrable On char  4757613bff6b: P2 M Global Theory Companion Theory Adelic Theta Series Thc Int integrable On char  4757613bff6b
-- statement:
--   The P2 M Global Theory Companion Theory Adelic Theta Series Thc Int integrable On char  4757613bff6b construction uses the P2 M Global Theory Companion Theory Adelic Theta Series Thc Int integrable On char  4757613bff6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCIntLtrSubThetaCConst.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCIntLtrSubThetaCConst.lean#L67-L71

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_78.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntLtrSubThetaCConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicThetaSeries
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
open GlobalTheory.CompanionTheory.AdelicThetaSeries.ThcInt

theorem P2M_GlobalTheory_CompanionTheory_AdelicThetaSeries_ThcInt_integrableOn_char__4757613bff6b (ω : HeckeCharacter k) :
    IntegrableOn (fun u : normOneSubgroup k ↦ (ω.toIdele (u : IdeleGroup k) : ℂ))
      (normOneFundamentalDomain k) (normOneMeasure k) := by sorry

alias «GlobalTheory».«CompanionTheory».«AdelicThetaSeries».«ThcInt».«integrableOn_char'» := P2M_GlobalTheory_CompanionTheory_AdelicThetaSeries_ThcInt_integrableOn_char__4757613bff6b
