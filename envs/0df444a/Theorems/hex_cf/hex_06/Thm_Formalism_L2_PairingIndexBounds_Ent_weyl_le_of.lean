-- Prove2me | Theorems.hex_cf.hex_06.Thm_Formalism_L2_PairingIndexBounds_Ent_weyl_le_of
-- name    : Formalism.L2.PairingIndexBounds.Ent.weyl_le_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:22:26.252635+00:00
-- url     : https://prove2.me/theorems/cf06edae-bb35-5049-828d-88f3b1b003c9
-- title:
--   Ent: weyl le of
-- statement:
--   The Ent construction uses the weyl le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L250-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L250-L265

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

theorem Formalism.L2.PairingIndexBounds.Ent.weyl_le_of {R : Type} [CommRing R] {n : ℕ} (ν : Fin n → ℕ) (hν : Antitone ν)
    (S : Set (MvPolynomial (Fin n × Fin n) R)) (h0 : hw R le_rfl ν ∈ Submodule.span R S)
    (hS : ∀ a b : Fin n, a ≠ b → ∀ k, ∀ f ∈ S, rowDiv R a b k f ∈ Submodule.span R S) :
    weyl R n n le_rfl ν ≤ Submodule.span R S := by sorry
