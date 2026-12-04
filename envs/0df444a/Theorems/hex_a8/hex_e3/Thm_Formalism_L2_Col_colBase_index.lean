-- Prove2me | Theorems.hex_a8.hex_e3.Thm_Formalism_L2_Col_colBase_index
-- name    : Formalism.L2.Col.colBase_index
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:13:19.258253+00:00
-- url     : https://prove2.me/theorems/a8e305e6-8466-54fa-b88a-59d59f539f6e
-- title:
--   Col: col Base index
-- statement:
--   The Col construction uses the col Base index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L517-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L517-L522

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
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
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (n : ℕ) [NeZero n]

theorem Formalism.L2.Col.colBase_index (hPr : Pr.Ok) (u : Pr.Word) :
    (baseLb X.E n (Pr.vT u)).toAddSubgroup.relIndex
      (Submodule.span (𝓞 X.E) (Formalism.BasicNotions.dualSet (hc.sig : X.E →+* X.E) (1 : Matrix (Fin n) (Fin n) X.E)
        (baseLb X.E n (Pr.vT u)))).toAddSubgroup = Pr.T u ^ (2 * X.f) := by sorry
