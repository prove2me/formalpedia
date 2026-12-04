-- Prove2me | Theorems.hex_a0.hex_4e.Thm_P2M_Formalism_L2_SG_Pf_RegroupPf_crd_inj__c110352cda95
-- name    : P2M_Formalism_L2_SG_Pf_RegroupPf_crd_inj__c110352cda95
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:49:01.662266+00:00
-- url     : https://prove2.me/theorems/a04ed281-592d-539d-9394-0965dfa995a6
-- title:
--   P2 M Formalism L2 SG Pf Regroup Pf crd inj  c110352cda95: P2 M Formalism L2 SG Pf Regroup Pf crd inj  c110352cda95
-- statement:
--   The P2 M Formalism L2 SG Pf Regroup Pf crd inj  c110352cda95 construction uses the P2 M Formalism L2 SG Pf Regroup Pf crd inj  c110352cda95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfStabN.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfStabN.lean#L140-L145

import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Definitions.hex_4b.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
open Matrix
open scoped TensorProduct

theorem P2M_Formalism_L2_SG_Pf_RegroupPf_crd_inj__c110352cda95 {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) {y y' : (VS D).V} (h : X.crd y = X.crd y') : y = y' := by sorry

alias «Formalism».«L2».«SG».«Pf».«RegroupPf».«crd_inj'» := P2M_Formalism_L2_SG_Pf_RegroupPf_crd_inj__c110352cda95
