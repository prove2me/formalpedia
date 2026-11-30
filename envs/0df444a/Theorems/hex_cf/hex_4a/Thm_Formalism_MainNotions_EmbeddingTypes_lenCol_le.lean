-- Prove2me | Theorems.hex_cf.hex_4a.Thm_Formalism_MainNotions_EmbeddingTypes_lenCol_le
-- name    : Formalism.MainNotions.EmbeddingTypes.lenCol_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:22:21.218899+00:00
-- url     : https://prove2.me/theorems/cf4afe3e-c7d9-42aa-aad4-7a41a9a1262e
-- title:
--   Embedding Types: len Col le
-- statement:
--   The Embedding Types construction uses the len Col le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L514-L520
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L514-L520

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes

theorem Formalism.MainNotions.EmbeddingTypes.lenCol_le (e' j n m : ℕ) (vd h0 : ℚ) (hvd : 0 ≤ vd) (hj : j ≤ n * m) :
    (e' : ℚ) + (j : ℚ) * ((e' : ℚ) + vd) + 2 * vd + h0 ≤
      (e' : ℚ) + (n : ℚ) * (m : ℚ) * ((e' : ℚ) + vd) + 2 * vd + h0 := by sorry
