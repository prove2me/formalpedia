-- Prove2me | Theorems.hex_81.hex_4c.Thm_Formalism_L2_Col_colLevS_mem_iff
-- name    : Formalism.L2.Col.colLevS_mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:25:44.201807+00:00
-- url     : https://prove2.me/theorems/814cdc54-dbe4-5d34-903d-1a72e7a365f7
-- title:
--   Col: col Lev S mem iff
-- statement:
--   The Col construction uses the col Lev S mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlLev.lean#L25-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlLev.lean#L25-L51

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']

theorem Formalism.L2.Col.colLevS_mem_iff {j : ℕ} (hj : j ≤ R.m) (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k')
    (M : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)) :
    M ∈ (colLevS Ch j w).H ↔
      InJ (aOf R j) R.t (fcOf R j) (decide (j = R.m)) ((M : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by sorry
