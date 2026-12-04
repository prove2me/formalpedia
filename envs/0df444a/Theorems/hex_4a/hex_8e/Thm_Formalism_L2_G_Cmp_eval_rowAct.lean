-- Prove2me | Theorems.hex_4a.hex_8e.Thm_Formalism_L2_G_Cmp_eval_rowAct
-- name    : Formalism.L2.G.Cmp.eval_rowAct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:42.830232+00:00
-- url     : https://prove2.me/theorems/4a8e1cea-52da-5ad1-a266-a2a6d9f60bab
-- title:
--   Cmp: eval row Act
-- statement:
--   The Cmp construction uses the eval row Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/EvenBlockRowActionEval.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/EvenBlockRowActionEval.lean#L14-L22

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {K : Type} [Field K] {k n : ℕ}

theorem Formalism.L2.G.Cmp.eval_rowAct (g : Matrix (Fin k) (Fin k) K) (f : MvPolynomial (Fin k × Fin n) K) (z : Matrix (Fin k) (Fin n) K) :
    eval (fun x => z x.1 x.2) (rowAct K g f) = eval (fun x => (g * z) x.1 x.2) f := by sorry
