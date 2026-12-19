-- Prove2me | Theorems.hex_b8.hex_26.Thm_PositivityTheory_RgUd_Exp_Final_expBound_of
-- name    : PositivityTheory.RgUd.Exp.Final.expBound_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:18:00.237532+00:00
-- url     : https://prove2.me/theorems/b826d279-d909-5d0b-8c9e-0c895abe3e11
-- title:
--   Final: exp Bound of
-- statement:
--   The Final construction uses the exp Bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/ExpBoundOf.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/ExpBoundOf.lean#L20-L20

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_6c.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_FirstPairExistence_ExistsPairFirst
import Definitions.hex_44.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_IrreducibleFactors_FactorIrr
import Definitions.hex_7c.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ContragredientSwap_IsIrreducibleOfContraSwap
import Definitions.hex_81.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ThetaProducts_ThetaProd
import Definitions.hex_c8.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterTheta_HasCentralCharCompThetaW
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Definitions.hex_56.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ExpBoundOf
import Theorems.hex_ce.hex_d6.Thm_PositivityTheory_RgUd_Exp_expBound_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Final
open PositivityTheory.RgUd.Exp
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Exp.Final.expBound_of : ExpLow k → ExpBound k := by sorry
