-- Prove2me | Theorems.hex_80.hex_6d.Thm_P2M_GlobalTheory_Cyc_DiffSmall_norm_sub_le_max__2d1b428afeb0
-- name    : P2M_GlobalTheory_Cyc_DiffSmall_norm_sub_le_max__2d1b428afeb0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T14:03:35.052619+00:00
-- url     : https://prove2.me/theorems/806dd0e4-ef1d-5cc2-a7ab-ca667f076294
-- title:
--   P2 M Global Theory Cyc Diff Small norm sub le max  2d1b428afeb0: P2 M Global Theory Cyc Diff Small norm sub le max  2d1b428afeb0
-- statement:
--   The P2 M Global Theory Cyc Diff Small norm sub le max  2d1b428afeb0 construction uses the P2 M Global Theory Cyc Diff Small norm sub le max  2d1b428afeb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNormGe.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNormGe.lean#L25-L27

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4c.hex_56.Def_Formalism_LocalToGlobal_ProjectiveLattices_AvMono
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjectiveStatement
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersEqSumZetaPowStatement
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNormGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Cyc
open GlobalTheory.Cyc.DiffSmall
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_Cyc_DiffSmall_norm_sub_le_max__2d1b428afeb0 (a b : Om l) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by sorry

alias «GlobalTheory».«Cyc».«DiffSmall».«norm_sub_le_max'» := P2M_GlobalTheory_Cyc_DiffSmall_norm_sub_le_max__2d1b428afeb0
