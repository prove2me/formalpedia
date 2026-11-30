-- Prove2me | Theorems.hex_5a.hex_d0.Thm_Formalism_L2_PairingIndexBounds_Ent_count_odd
-- name    : Formalism.L2.PairingIndexBounds.Ent.count_odd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:59.1178+00:00
-- url     : https://prove2.me/theorems/5ad05fc7-979a-5b07-975d-fef1e3ff16f4
-- title:
--   Ent: count odd
-- statement:
--   The Ent construction uses the count odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L359-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L359-L406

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

theorem Formalism.L2.PairingIndexBounds.Ent.count_odd {n c : ℕ} (μ : Fin n → ℕ) (hμ : Antitone μ) (hc : ∀ t, μ t ≤ c) (s : Fin n) :
    (Finset.univ.filter fun k : Fin c => n - colH μ k.val = s.val + 1).card =
      (fun t : Fin n => c - μ t.rev) s - nuNext (fun t : Fin n => c - μ t.rev) s := by sorry
