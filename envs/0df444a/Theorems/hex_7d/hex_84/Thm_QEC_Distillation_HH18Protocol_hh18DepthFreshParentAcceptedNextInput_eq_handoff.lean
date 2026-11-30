-- Prove2me | Theorems.hex_7d.hex_84.Thm_QEC_Distillation_HH18Protocol_hh18DepthFreshParentAcceptedNextInput_eq_handoff
-- name    : QEC.Distillation.HH18Protocol.hh18DepthFreshParentAcceptedNextInput_eq_handoff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T19:33:54.377099+00:00
-- url     : https://prove2.me/theorems/7d84db32-40e5-4ef6-bfc0-6a6a375f2464
-- title:
--   HH18 Protocol: hh18 Depth Fresh Parent Accepted Next Input eq handoff
-- statement:
--   The HH18 Protocol construction uses the hh18 Depth Fresh Parent Accepted Next Input eq handoff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Core/Protocol.lean#L832-L838
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Core/Protocol.lean#L832-L838

import Definitions.hex_e3.hex_1c.Def_QEC_Distillation_LowOverheadProtocol_Core_OutputHandoff
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_49.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Core_Protocol
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Protocol
open Coding Semantics
open Coding.PauliSymplectic
open Semantics.Qubit
open scoped BigOperators
universe u
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Protocol.instProtocolClassicalDecidable
attribute [local instance] QEC.Distillation.HH18Protocol.instProtocolClassicalDecidable
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
open OneQubitMagic

theorem QEC.Distillation.HH18Protocol.hh18DepthFreshParentAcceptedNextInput_eq_handoff
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : hh18InitialSmallDomain epsilon) (depth : Nat)
    (source : BatchOutputPort × Fin resourceCount) :
    hh18DepthFreshParentAcceptedNextInput epsilon hsmall depth source =
      hh18AcceptedOutputAsNextInput (hh18ErrorIteration epsilon hsmall depth) := by sorry
