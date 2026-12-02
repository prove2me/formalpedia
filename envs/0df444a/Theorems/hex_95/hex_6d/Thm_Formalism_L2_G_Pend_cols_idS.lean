-- Prove2me | Theorems.hex_95.hex_6d.Thm_Formalism_L2_G_Pend_cols_idS
-- name    : Formalism.L2.G.Pend.cols_idS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:35:38.39184+00:00
-- url     : https://prove2.me/theorems/956d74af-0df8-5e14-8144-a65c5d7bc1a5
-- title:
--   Pend: cols id S
-- statement:
--   The Pend construction uses the cols id S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L540-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L540-L550

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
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
variable {R : Type*} [CommRing R]

theorem Formalism.L2.G.Pend.cols_idS {N N' : ℕ} (hN : N ≤ N') (y : Matrix (Fin N') (Fin N') R) (d : Matrix (Fin N) (Fin N') R)
    (sh : Fin N → Fin N') (hsh : ∀ t, (sh t).val = N' - N + t.val) {ι : Type*} (T : Finset ι)
    (x : ι → Fin N → ℕ → R) (h : ι → ℕ) (hh : ∀ k, h k ≤ N) :
    (y.adjugate.submatrix sh id * d.transpose).det ^ T.card * y.det ^ (∑ k ∈ T, (N' - h k)) *
        ∏ k ∈ T, (catM (h k) (y.adjugate.submatrix sh id * d.transpose).adjugate (x k)).det =
      (y.adjugate.submatrix sh id * d.transpose).det ^ (∑ k ∈ T, (N - h k)) * y.det ^ (T.card * (N' - 1)) *
        ∏ k ∈ T, (catM (h k) y (mulC d.transpose (x k))).det := by sorry
