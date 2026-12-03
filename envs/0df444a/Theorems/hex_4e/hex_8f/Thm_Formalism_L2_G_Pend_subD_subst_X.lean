-- Prove2me | Theorems.hex_4e.hex_8f.Thm_Formalism_L2_G_Pend_subD_subst_X
-- name    : Formalism.L2.G.Pend.subD_subst_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:03.153879+00:00
-- url     : https://prove2.me/theorems/4e8fb119-c30f-5795-86f6-d76b8f2821aa
-- title:
--   Pend: sub D subst X
-- statement:
--   The Pend construction uses the sub D subst X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L729-L739
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L729-L739

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.subD_subst_X (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v))
    (x : Σ v : Fin (X.Fl.Pj j).nV, Fin ((X.Fl.Pj j).n' v) × (Fin ((X.Fl.Pj j).m + 1) × Fin ((X.Fl.Pj j).m + 1))) :
    subD X Kc j ((X.Pj j).subst (fun v s => (X.Pj j).gPos v s ((A v)⁻¹ : GL _ _)) (MvPolynomial.X x)) =
      (((mAt X Kc j (idxJ X j x).1 (idxJ X j x).2.1 ((glAt X j A (idxJ X j x).1)⁻¹ : GL _ _)).map (cD X Kc j)) *
        ySub X Kc j (idxJ X j x).1 (idxJ X j x).2.1) (idxJ X j x).2.2.1 (idxJ X j x).2.2.2 := by sorry
