-- Prove2me | Theorems.hex_5c.hex_26.Thm_P2M_GlobalTheory_SnMass_VolN_CovH_eI_ne_wI__c49499348b48
-- name    : P2M_GlobalTheory_SnMass_VolN_CovH_eI_ne_wI__c49499348b48
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:18.388005+00:00
-- url     : https://prove2.me/theorems/5c264a73-76e6-5c3b-be3f-2414d2141e8e
-- title:
--   P2 M Global Theory Sn Mass Vol N Cov H e I ne w I  c49499348b48: P2 M Global Theory Sn Mass Vol N Cov H e I ne w I  c49499348b48
-- statement:
--   The P2 M Global Theory Sn Mass Vol N Cov H e I ne w I  c49499348b48 construction uses the P2 M Global Theory Sn Mass Vol N Cov H e I ne w I  c49499348b48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L279-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L279-L284

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase

theorem P2M_GlobalTheory_SnMass_VolN_CovH_eI_ne_wI__c49499348b48 (k r : ℕ) (a : Fin r) (l : Fin (k + 1)) : eI k r a ≠ wI k r l := by sorry

alias «GlobalTheory».«SnMass».«VolN».«CovH».«eI_ne_wI'» := P2M_GlobalTheory_SnMass_VolN_CovH_eI_ne_wI__c49499348b48
