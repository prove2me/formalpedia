-- Prove2me | Theorems.hex_cd.hex_d9.Thm_Formalism_L2_Col_colUSym_eq_lev
-- name    : Formalism.L2.Col.colUSym_eq_lev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:36.915537+00:00
-- url     : https://prove2.me/theorems/cdd9be41-5194-5d1a-b104-9fa80db5e685
-- title:
--   Col: col USym eq lev
-- statement:
--   The Col construction uses the col USym eq lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L106-L112

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (hc : Formalism.BasicNotions.CMData X.F X.E) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.colUSym_eq_lev (u : Pr.Word) {j : ℕ} (hj : j + 1 = R.m) :
    colUSym hc Ch u j = Formalism.L2.DIV.lev hc 1 1
        (parDat (r_le_N_of_le hj.ge) R.t j (rPsymF Ch) (fun w => extChi fun s => Ch.chi s w)) ⊓
      ⨅ Q ∈ Pr.vT u, mirAt (F := X.F) (R.N j) Q := by sorry
