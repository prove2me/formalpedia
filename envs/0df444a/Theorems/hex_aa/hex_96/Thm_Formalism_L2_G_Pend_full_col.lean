-- Prove2me | Theorems.hex_aa.hex_96.Thm_Formalism_L2_G_Pend_full_col
-- name    : Formalism.L2.G.Pend.full_col
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:35.413956+00:00
-- url     : https://prove2.me/theorems/aa963919-e37c-5ade-a042-a7dedde78867
-- title:
--   Pend: full col
-- statement:
--   The Pend construction uses the full col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L430-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L430-L442

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.full_col (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) :
    (Matrix.of fun i t : Fin (NN X.G.P.m X.t j) =>
      ∑ b, xd X Kc j v s x b i.val * yMat X Kc j v s b (Fin.castLE (NN_le X j) t)).det =
      algebraMap X.G.Kf (DA X Kc j) (Matrix.of fun a i : Fin (NN X.G.P.m X.t j) => x a i.val).det *
        (dyMat X Kc j v s).det := by sorry
