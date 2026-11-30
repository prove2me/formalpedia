-- Prove2me | Theorems.hex_be.hex_10.Thm_P2M_GlobalTheory_SnMass_VolN_CovH_esI_ne_wI__11470d8efcaa
-- name    : P2M_GlobalTheory_SnMass_VolN_CovH_esI_ne_wI__11470d8efcaa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:17.026839+00:00
-- url     : https://prove2.me/theorems/be10774f-7869-50cf-bd97-788ec78fa2ab
-- title:
--   P2 M Global Theory Sn Mass Vol N Cov H es I ne w I  11470d8efcaa: P2 M Global Theory Sn Mass Vol N Cov H es I ne w I  11470d8efcaa
-- statement:
--   The P2 M Global Theory Sn Mass Vol N Cov H es I ne w I  11470d8efcaa construction uses the P2 M Global Theory Sn Mass Vol N Cov H es I ne w I  11470d8efcaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L286-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L286-L292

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

theorem P2M_GlobalTheory_SnMass_VolN_CovH_esI_ne_wI__11470d8efcaa (k r : ℕ) (a : Fin r) (l : Fin (k + 1)) : esI k r a ≠ wI k r l := by sorry

alias «GlobalTheory».«SnMass».«VolN».«CovH».«esI_ne_wI'» := P2M_GlobalTheory_SnMass_VolN_CovH_esI_ne_wI__11470d8efcaa
