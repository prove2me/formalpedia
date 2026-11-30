-- Prove2me | Theorems.hex_92.hex_c6.Thm_Formalism_MainNotions_N_K_SplitLatticeDiagonal_splitL_diag
-- name    : Formalism.MainNotions.N.K.SplitLatticeDiagonal.splitL_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:21:34.538075+00:00
-- url     : https://prove2.me/theorems/92c69a02-aa17-4930-8d7e-50e8c35f602e
-- title:
--   Split Lattice Diagonal: split L diag
-- statement:
--   The Split Lattice Diagonal construction uses the split L diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/AdmG5OfAdm51AdmG5.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/AdmG5OfAdm51AdmG5.lean#L32-L41

import Mathlib
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_d8.hex_1c.Def_Formalism_AdmissibleDesigns_AdmG5OfAdm51AdmG5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.SplitLatticeDiagonal
variable {K : Type} [Field K] (a b n : ℕ) (hn : n = a + b)

theorem Formalism.MainNotions.N.K.SplitLatticeDiagonal.splitL_diag (c : K) (u : Fin n → K) (k : Fin n) :
    (splitL a b n hn).symm ((splitL a b n hn u).1, c • (splitL a b n hn u).2) k =
      (if (k : ℕ) < a then 1 else c) * u k := by sorry
