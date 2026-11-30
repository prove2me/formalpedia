-- Prove2me | Theorems.hex_a8.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_RowTiePSplit_X_sub_mul_basis
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePSplit.X_sub_mul_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T03:29:56.615467+00:00
-- url     : https://prove2.me/theorems/a8f04cf8-afac-4400-94c4-eaeff6862f4a
-- title:
--   Row Tie PSplit: X sub mul basis
-- statement:
--   The Row Tie PSplit construction uses the X sub mul basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePSplitLA.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePSplitLA.lean#L102-L108

import Definitions.hex_37.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePSplitDef
import Definitions.hex_cd.hex_9e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePSplitLA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePSplit
open Polynomial Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePSplit.X_sub_mul_basis {ι : Type} [DecidableEq ι] {s : Finset ι} {v : ι → K} {i : ι} (hi : i ∈ s) :
    (X - Polynomial.C (v i)) * Lagrange.basis s v i =
      Polynomial.C (Lagrange.nodalWeight s v i) * Lagrange.nodal s v := by sorry
