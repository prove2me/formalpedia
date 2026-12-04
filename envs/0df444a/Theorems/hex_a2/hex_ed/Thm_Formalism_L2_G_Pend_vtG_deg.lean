-- Prove2me | Theorems.hex_a2.hex_ed.Thm_Formalism_L2_G_Pend_vtG_deg
-- name    : Formalism.L2.G.Pend.vtG_deg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:49:41.479854+00:00
-- url     : https://prove2.me/theorems/a2ed0a56-1011-573d-a43e-189022c32106
-- title:
--   Pend: vt G deg
-- statement:
--   The Pend construction uses the vt G deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L872-L917
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L872-L917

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

theorem Formalism.L2.G.Pend.vtG_deg (v : X.Pl) (s : Fin (X.G.P.n' v))
    (G : MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf) (hG : G ∈ VtG X m₀ lam) :
    IsWeightedHomogeneous (wG X m₀ v s) G (∑ t, nuOf (lamAt (lam v) s) t) := by sorry
