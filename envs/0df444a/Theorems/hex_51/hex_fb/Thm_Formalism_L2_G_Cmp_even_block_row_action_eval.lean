-- Prove2me | Theorems.hex_51.hex_fb.Thm_Formalism_L2_G_Cmp_even_block_row_action_eval
-- name    : Formalism.L2.G.Cmp.even_block_row_action_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:29.203793+00:00
-- url     : https://prove2.me/theorems/51fb727d-2f00-5677-b97d-f5baedb39d9a
-- title:
--   Cmp: even block row action eval
-- statement:
--   The Cmp construction uses the even block row action eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/EvenBlockRowActionEval.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/EvenBlockRowActionEval.lean#L24-L30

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

theorem Formalism.L2.G.Cmp.even_block_row_action_eval (g : Matrix (Fin k) (Fin k) K) (e : ℤ) (f : MvPolynomial (Fin k × Fin k) K)
    (z : Matrix (Fin k) (Fin k) K) :
    z.det ^ e * eval (fun x => z x.1 x.2) (g.det ^ (-e) • rowAct K g⁻¹ f) =
      (g⁻¹ * z).det ^ e * eval (fun x => (g⁻¹ * z) x.1 x.2) f := by sorry
