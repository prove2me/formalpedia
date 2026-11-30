-- Prove2me | Theorems.hex_93.hex_5b.Thm_P2M_GlobalTheory_SnMass_VolN_CovH_idx_cases__8eb58e945396
-- name    : P2M_GlobalTheory_SnMass_VolN_CovH_idx_cases__8eb58e945396
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:16:08.229378+00:00
-- url     : https://prove2.me/theorems/935bf7e4-5c5b-4a0a-b0da-793d9f944161
-- title:
--   P2 M Global Theory Sn Mass Vol N Cov H idx cases  8eb58e945396: P2 M Global Theory Sn Mass Vol N Cov H idx cases  8eb58e945396
-- statement:
--   The P2 M Global Theory Sn Mass Vol N Cov H idx cases  8eb58e945396 construction uses the P2 M Global Theory Sn Mass Vol N Cov H idx cases  8eb58e945396 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L270-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L270-L277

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

theorem P2M_GlobalTheory_SnMass_VolN_CovH_idx_cases__8eb58e945396 (k r : ℕ) (i : Fin (2 * r + k + 1)) :
    (∃ a, i = eI k r a) ∨ (∃ l, i = wI k r l) ∨ ∃ a, i = esI k r a := by sorry

alias «GlobalTheory».«SnMass».«VolN».«CovH».«idx_cases'» := P2M_GlobalTheory_SnMass_VolN_CovH_idx_cases__8eb58e945396
