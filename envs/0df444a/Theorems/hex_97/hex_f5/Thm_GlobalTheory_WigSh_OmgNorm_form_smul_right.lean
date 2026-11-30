-- Prove2me | Theorems.hex_97.hex_f5.Thm_GlobalTheory_WigSh_OmgNorm_form_smul_right
-- name    : GlobalTheory.WigSh.OmgNorm.form_smul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:17:38.255943+00:00
-- url     : https://prove2.me/theorems/97f57b27-2083-5de2-ab1f-2c87f496709f
-- title:
--   Omg Norm: form smul right
-- statement:
--   The Omg Norm construction uses the form smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormSubRight.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormSubRight.lean#L36-L37

import Mathlib
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormSubRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
noncomputable section
open GlobalTheory GlobalTheory.WigSh GlobalTheory.WigSh.OmgNorm
open Formalism.FourierDecayAlt.P.Dx2.DF
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)

theorem GlobalTheory.WigSh.OmgNorm.form_smul_right (c : ℂ) (u w : Fin m → ℂ) : herm H w (c • u) = star c * herm H w u := by sorry
