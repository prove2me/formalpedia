-- Prove2me | Theorems.hex_59.hex_af.Thm_GlobalTheory_inCC_inv_entry_smul
-- name    : GlobalTheory.inCC_inv_entry_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:36.20532+00:00
-- url     : https://prove2.me/theorems/59afe38b-559a-5f33-affc-59042342d034
-- title:
--   Global Theory: in CC inv entry smul
-- statement:
--   The Global Theory construction uses the in CC inv entry smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InverseEntrySmulCapelliEigenfunctionSum.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InverseEntrySmulCapelliEigenfunctionSum.lean#L25-L34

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

theorem GlobalTheory.inCC_inv_entry_smul {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (c j : Fin (2 * r + k + 1)) {A : ℝ} {m : ℕ}
    {F : B.Mat k r → (Wq →L[ℂ] Wp)} (hF : B.InCC A m F) :
    B.InCC (A - 1) m (fun g : B.Mat k r => g⁻¹ c j • F g) := by sorry
