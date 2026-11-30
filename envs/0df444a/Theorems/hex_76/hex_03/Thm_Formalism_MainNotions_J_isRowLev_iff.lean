-- Prove2me | Theorems.hex_76.hex_03.Thm_Formalism_MainNotions_J_isRowLev_iff
-- name    : Formalism.MainNotions.J.isRowLev_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:46:10.238056+00:00
-- url     : https://prove2.me/theorems/76039faa-041f-5701-a7d4-5df54549ef47
-- title:
--   J: is Row Lev iff
-- statement:
--   The J construction uses the is Row Lev iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLp.lean#L114-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLp.lean#L114-L155

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_fc.hex_86.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Finset Matrix

theorem Formalism.MainNotions.J.isRowLev_iff {n : ℕ} {F : Type} [Field F] (k rS : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    StandardLattice.IsRowLev k rS A ↔ Pat (rowS k rS n) A := by sorry
