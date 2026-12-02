-- Prove2me | Theorems.hex_a5.hex_08.Thm_Formalism_L2_G_Pend_ringHom_scale
-- name    : Formalism.L2.G.Pend.ringHom_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:36.391177+00:00
-- url     : https://prove2.me/theorems/a508217a-494f-5c02-8759-b910dfefdab1
-- title:
--   Pend: ring Hom scale
-- statement:
--   The Pend construction uses the ring Hom scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L706-L719
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L706-L719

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

theorem Formalism.L2.G.Pend.ringHom_scale {I R T : Type} [Fintype I] [DecidableEq I] [CommRing R] [CommRing T]
    (φ ψ : MvPolynomial I R →+* T) (c : I → T) (hC : ∀ a, φ (MvPolynomial.C a) = ψ (MvPolynomial.C a))
    (hX : ∀ x, φ (MvPolynomial.X x) = c x * ψ (MvPolynomial.X x)) (s : T) (G : MvPolynomial I R)
    (hG : ∀ m ∈ G.support, ∏ x, c x ^ m x = s) : φ G = s * ψ G := by sorry
