-- Prove2me | Theorems.hex_72.hex_fb.Thm_QEC_Distillation_BK15_NoisyInput_aBasisProjector_negative_eq_aOneDensity_toOperator
-- name    : QEC.Distillation.BK15.NoisyInput.aBasisProjector_negative_eq_aOneDensity_toOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T00:58:50.69982+00:00
-- url     : https://prove2.me/theorems/72fb1fcb-df3b-4a24-96fb-d1b5150d4539
-- title:
--   Noisy Input: a Basis Projector negative eq a One Density to Operator
-- statement:
--   The Noisy Input construction uses the a Basis Projector negative eq a One Density to Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/FifteenQubitH/NoisyInput.lean#L445-L458
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/FifteenQubitH/NoisyInput.lean#L445-L458

import Definitions.hex_dd.hex_cf.Def_QEC_Coding_Stabilizer_Measurement
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
import Definitions.hex_19.hex_53.Def_QEC_Distillation_Universality_HResourcePhase
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_6d.hex_9f.Def_QEC_Distillation_FifteenQubitH_NoisyInput
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK15
open QEC.Distillation.BK15.NoisyInput
open Semantics Semantics.Qubit
open OneQubitMagic
open Coding.PauliSymplectic
open scoped BigOperators TensorProduct
universe u v w
attribute [local instance 100] Fintype.ofFinite

theorem QEC.Distillation.BK15.NoisyInput.aBasisProjector_negative_eq_aOneDensity_toOperator :
    aBasisProjector .negative = aOneDensity.toOperator := by sorry
