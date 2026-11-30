-- Prove2me | Theorems.hex_c3.hex_1b.Thm_Formalism_L2_PairingIndexBounds_Ent_det_catM_rev
-- name    : Formalism.L2.PairingIndexBounds.Ent.det_catM_rev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:39.573805+00:00
-- url     : https://prove2.me/theorems/c31b52ab-849a-563c-b756-39e99ced664a
-- title:
--   Ent: det cat M rev
-- statement:
--   The Ent construction uses the det cat M rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L626-L644
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L626-L644

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {S : Type*} [CommRing S] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.det_catM_rev (h : ℕ) (hh : h ≤ n) (y : Matrix (Fin n) (Fin n) S) (x : Fin n → ℕ → S)
    (hx : ∀ a i, x a i = if i + a.val + 1 = n then 1 else 0) :
    ((Equiv.Perm.sign (revTail n h hh) : ℤ) : S) * (catM h y x).det =
      (Matrix.of fun p q : Fin (n - h) => y (Fin.castLE (Nat.sub_le n h) p) (Fin.castLE (Nat.sub_le n h) q)).det := by sorry
