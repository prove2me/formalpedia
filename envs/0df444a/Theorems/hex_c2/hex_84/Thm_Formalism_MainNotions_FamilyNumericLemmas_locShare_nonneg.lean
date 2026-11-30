-- Prove2me | Theorems.hex_c2.hex_84.Thm_Formalism_MainNotions_FamilyNumericLemmas_locShare_nonneg
-- name    : Formalism.MainNotions.FamilyNumericLemmas.locShare_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:25:26.969934+00:00
-- url     : https://prove2.me/theorems/c284551c-620d-5ffc-bb26-2b529d921258
-- title:
--   Family Numeric Lemmas: loc Share nonneg
-- statement:
--   The Family Numeric Lemmas construction uses the loc Share nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FamilyStatementsLocal.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FamilyStatementsLocal.lean#L30-L32

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FamilyNumericLemmas
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Filter Topology

theorem Formalism.MainNotions.FamilyNumericLemmas.locShare_nonneg (D : D7) (eV : VecAt D) (CL : ℝ) (hL : lawL D eV CL) (k : Fin 2) (S : Finset (Tup D k)) :
    0 ≤ locShare D eV k S := by sorry
