-- Prove2me | Theorems.hex_a8.hex_4a.Thm_GlobalTheory_ckOn_inv_entry
-- name    : GlobalTheory.ckOn_inv_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:23.40004+00:00
-- url     : https://prove2.me/theorems/a84a84dd-b1e9-53d3-9222-01c8b1503ba7
-- title:
--   Global Theory: ck On inv entry
-- statement:
--   The Global Theory construction uses the ck On inv entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InverseEntrySmulCapelliEigenfunctionSum.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InverseEntrySmulCapelliEigenfunctionSum.lean#L16-L23

import Mathlib
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CovectorMultiplierShift
import Definitions.hex_03.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EhInvEntry
import Definitions.hex_0a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliModuleModel
import Definitions.hex_41.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InverseEntrySmulCapelliEigenfunctionSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Finset
open GlobalTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.ckOn_inv_entry (k r : ℕ) (c j : Fin (2 * r + k + 1)) :
    B.CkOn ⊤ (B.GV k r) (fun y : B.Mat k r => y⁻¹ c j) := by sorry
