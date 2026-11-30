-- Prove2me | Theorems.hex_cd.hex_69.Thm_QEC_Distillation_Triorthogonal_BH12Protocol_logicalABasisProjector_adjoint
-- name    : QEC.Distillation.Triorthogonal.BH12Protocol.logicalABasisProjector_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T17:09:22.381019+00:00
-- url     : https://prove2.me/theorems/cd690bf0-aed1-46ee-8461-46dbff997158
-- title:
--   BH12 Protocol: logical ABasis Projector adjoint
-- statement:
--   The BH12 Protocol construction uses the logical ABasis Projector adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Protocol.lean#L2663-L2682
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Protocol.lean#L2663-L2682

import Definitions.hex_fa.hex_b8.Def_QEC_Distillation_Triorthogonal_EvenFamily
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_ed.hex_1e.Def_QEC_Distillation_Triorthogonal_Protocol
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open QEC.Distillation.Triorthogonal.BH12Protocol
open Semantics
open Coding
open Coding.PauliSymplectic
open BH12EvenFamily
open BH12NoisyInjection
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u

theorem QEC.Distillation.Triorthogonal.BH12Protocol.logicalABasisProjector_adjoint {q : Nat} (a : OddRow q)
    (outcome : StabilizerOutcome) :
    LinearMap.adjoint (logicalABasisProjector a outcome) =
      logicalABasisProjector a outcome := by sorry
