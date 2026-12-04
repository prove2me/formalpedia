-- Prove2me | Theorems.hex_9d.hex_a4.Thm_GlobalTheory_Pst_frobUr_bijective
-- name    : GlobalTheory.Pst.frobUr_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:49.283153+00:00
-- url     : https://prove2.me/theorems/9da4c66b-9ae8-52f2-9811-f7d8d0272cae
-- title:
--   Pst: frob Ur bijective
-- statement:
--   The Pst construction uses the frob Ur bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean#L77-L78

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Pst.frobUr_bijective : Function.Bijective (frobUr l) := by sorry
