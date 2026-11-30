-- Prove2me | Theorems.hex_82.hex_25.Thm_Formalism_L2_PairingIndexBounds_Ent_revTail_apply_ge
-- name    : Formalism.L2.PairingIndexBounds.Ent.revTail_apply_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:41.848218+00:00
-- url     : https://prove2.me/theorems/8225210a-861f-5963-8f78-9079ed188147
-- title:
--   Ent: rev Tail apply ge
-- statement:
--   The Ent construction uses the rev Tail apply ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L620-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L620-L624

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

theorem Formalism.L2.PairingIndexBounds.Ent.revTail_apply_ge (n h : ℕ) (hh : h ≤ n) (t : Fin n) (ht : ¬ t.val < n - h) :
    (revTail n h hh t).val = 2 * n - h - 1 - t.val := by sorry
