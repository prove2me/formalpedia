-- Prove2me | Theorems.hex_c9.hex_92.Thm_Formalism_L2_G_Pend_odd_bidet
-- name    : Formalism.L2.G.Pend.odd_bidet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:17:44.677838+00:00
-- url     : https://prove2.me/theorems/c992e592-463a-5127-8c5d-9132ddb8e42f
-- title:
--   Pend: odd bidet
-- statement:
--   The Pend construction uses the odd bidet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L563-L632
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L563-L632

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.odd_bidet (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (K : ℕ) (sz : Fin K → ℕ)
    (hsz : ∀ k, sz k ≤ NN X.G.P.m X.t j) (I : ∀ k, Fin (sz k) → Fin (NN X.G.P.m X.t j))
    (h1 : ((∑ k, sz k : ℕ) : ℤ) = (NN X.G.P.m X.t j : ℤ) * cMu X j v s - szMu X j v s)
    (h2 : (((Finset.univ.filter fun k => 0 < sz k).card : ℕ) : ℤ) ≤ cMu X j v s) :
    (yMat X Kc j v s).det ^ (-exY X j v s).toNat * (YtMat X Kc j v s).det ^ (-exT X j v s).toNat ∣
      (∏ k, (Matrix.of fun p q : Fin (sz k) => (YtMat X Kc j v s).adjugate (I k p) (Fin.castLE (hsz k) q)).det) *
        ((yMat X Kc j v s).det ^ (exY X j v s).toNat * (YtMat X Kc j v s).det ^ (exT X j v s).toNat) := by sorry
