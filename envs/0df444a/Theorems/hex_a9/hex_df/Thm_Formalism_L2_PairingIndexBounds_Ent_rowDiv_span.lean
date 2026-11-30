-- Prove2me | Theorems.hex_a9.hex_df.Thm_Formalism_L2_PairingIndexBounds_Ent_rowDiv_span
-- name    : Formalism.L2.PairingIndexBounds.Ent.rowDiv_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:28:04.830677+00:00
-- url     : https://prove2.me/theorems/a9df44a8-7b69-5b02-b2d1-2844738775d3
-- title:
--   Ent: row Div span
-- statement:
--   The Ent construction uses the row Div span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L56-L61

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
variable {R : Type*} [CommRing R]

theorem Formalism.L2.PairingIndexBounds.Ent.rowDiv_span {n : ℕ} (a b : Fin n) (k : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) R))
    (hS : ∀ f ∈ S, rowDiv R a b k f ∈ Submodule.span R S) :
    ∀ f ∈ Submodule.span R S, rowDiv R a b k f ∈ Submodule.span R S := by sorry
