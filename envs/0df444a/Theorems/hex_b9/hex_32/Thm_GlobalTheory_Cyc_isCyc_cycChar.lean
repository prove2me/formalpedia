-- Prove2me | Theorems.hex_b9.hex_32.Thm_GlobalTheory_Cyc_isCyc_cycChar
-- name    : GlobalTheory.Cyc.isCyc_cycChar
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:08:11.501164+00:00
-- url     : https://prove2.me/theorems/b932663b-6047-4239-afda-2bc7c0e78cca
-- title:
--   Cyc: is Cyc cyc Char
-- statement:
--   The Cyc construction uses the is Cyc cyc Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCycCycChar.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCycCycChar.lean#L13-L29

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc

theorem GlobalTheory.Cyc.isCyc_cycChar (l : ℕ) [Fact l.Prime] :
    _root_.GlobalTheory.Cyc.IsCyc (_root_.GlobalTheory.Cyc.cycChar l) := by sorry
