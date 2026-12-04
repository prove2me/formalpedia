-- Prove2me | Theorems.hex_d9.hex_96.Thm_Formalism_L2_G_Pend_vtOddDeg
-- name    : Formalism.L2.G.Pend.vtOddDeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:39.914156+00:00
-- url     : https://prove2.me/theorems/d99610c8-fd1b-55fb-bd2d-15e60c214b63
-- title:
--   Pend: vt Odd Deg
-- statement:
--   The Pend construction uses the vt Odd Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L934-L957
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L934-L957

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
open MvPolynomial Formalism.GradedWeylDivisibility Classical
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (m₀ : ℕ) (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)

theorem Formalism.L2.G.Pend.vtOddDeg (j : ℕ) (G : (X.Pj j).Xsp) (hG : G ∈ (X.Pj j).Vtup) (v : X.Pl) (s : Fin (X.G.P.n' v)) (ho : IsOddPos s) :
    ∃ d : ℕ, (d : ℤ) = (NN X.G.P.m X.t j : ℤ) * cMu X j v s - szMu X j v s ∧
      IsWeightedHomogeneous (wBk X j v s) G d := by sorry
