-- Prove2me | Theorems.hex_c2.hex_d8.Thm_P2M_Formalism_L2_G_Pend_dvd_smul__b239d05baf6d
-- name    : P2M_Formalism_L2_G_Pend_dvd_smul__b239d05baf6d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:17:59.008666+00:00
-- url     : https://prove2.me/theorems/c2d8cff0-fb9d-5c47-962f-9f3714edd6dd
-- title:
--   P2 M Formalism L2 G Pend dvd smul  b239d05baf6d: P2 M Formalism L2 G Pend dvd smul  b239d05baf6d
-- statement:
--   The P2 M Formalism L2 G Pend dvd smul  b239d05baf6d construction uses the P2 M Formalism L2 G Pend dvd smul  b239d05baf6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L698-L700
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L698-L700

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
open MvPolynomial Formalism.GradedWeylDivisibility
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
variable (j m₀ : ℕ) (hm : m₀ + 1 = NN X.G.P.m X.t j)
  (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
  (hlam : ∀ v s (i : Fin (m₀ + 1)), X.nuv v (j + 1) s (i.val + 1) = lam v s i + X.Fl.w v (j + 1) s)
variable (φ : MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf →ₐ[X.G.Kf] DA X Kc j)
  (hφ : ∀ v s a t, φ (MvPolynomial.X ⟨v, (s, (a, t))⟩) = ySub X Kc j v s (Fin.cast hm a) (Fin.cast hm t))

theorem P2M_Formalism_L2_G_Pend_dvd_smul__b239d05baf6d {A : Type*} [CommRing A] [Algebra X.G.Kf A] {a b : A} (c : X.G.Kf) (h : a ∣ b) : a ∣ c • b := by sorry

alias «Formalism».«L2».«G».«Pend».«dvd_smul'» := P2M_Formalism_L2_G_Pend_dvd_smul__b239d05baf6d
