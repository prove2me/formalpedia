-- Prove2me | Theorems.hex_ce.hex_d6.Thm_PositivityTheory_RgUd_Exp_expBound_of
-- name    : PositivityTheory.RgUd.Exp.expBound_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:48:07.81648+00:00
-- url     : https://prove2.me/theorems/ced6d49c-d76f-5bdc-a2f5-e8f9f0be6b90
-- title:
--   Exp: exp Bound of
-- statement:
--   The Exp construction uses the exp Bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/CentralCharacterZero/AsmCentralZero.lean#L114-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/CentralCharacterZero/AsmCentralZero.lean#L114-L139

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp
open PositivityTheory.RgUd.Exp.Asm

theorem PositivityTheory.RgUd.Exp.expBound_of (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    MoveLast k → MoveFirst k → ThetaProd k → ThetaFacts k → CentralProd2 k → ExpLow k → ExpBound k := by sorry
