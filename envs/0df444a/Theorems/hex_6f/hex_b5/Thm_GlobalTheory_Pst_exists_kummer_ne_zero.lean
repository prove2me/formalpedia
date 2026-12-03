-- Prove2me | Theorems.hex_6f.hex_b5.Thm_GlobalTheory_Pst_exists_kummer_ne_zero
-- name    : GlobalTheory.Pst.exists_kummer_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:54:39.033203+00:00
-- url     : https://prove2.me/theorems/6fb5ff72-018c-4d0c-89bd-f26c3a1f5c56
-- title:
--   Pst: exists kummer ne zero
-- statement:
--   The Pst construction uses the exists kummer ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LocalPrimeGaloisActionPeriodT.lean#L140-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LocalPrimeGaloisActionPeriodT.lean#L140-L152

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgEquivRootOfUnityEqPow
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open GlobalTheory GlobalTheory.Pst
variable (l : ℕ) [Fact l.Prime]
variable {l} (P : LocPrime l)

theorem GlobalTheory.Pst.exists_kummer_ne_zero : ∃ g, kummer P g ≠ 0 := by sorry
