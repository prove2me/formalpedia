-- Prove2me | Theorems.hex_9b.hex_4e.Thm_GlobalTheory_SepGeneric_separable_smul
-- name    : GlobalTheory.SepGeneric.separable_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:51:25.687233+00:00
-- url     : https://prove2.me/theorems/9b4e5b46-9e54-51b9-85df-79fd0ab17e3b
-- title:
--   Sep Generic: separable smul
-- statement:
--   The Sep Generic construction uses the separable smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSubmoduleAllCharpolySeparable.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemSubmoduleAllCharpolySeparable.lean#L47-L69

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_54.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSubmoduleAllCharpolySeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SepGeneric

theorem GlobalTheory.SepGeneric.separable_smul {K : Type} [Field K] {t : ℕ} (A : Matrix (Fin t) (Fin t) K) {c : K}
    (hc : c ≠ 0) (hA : A.charpoly.Separable) : (c • A).charpoly.Separable := by sorry
