-- Prove2me | Theorems.hex_86.hex_77.Thm_Formalism_FourierDecayAlt_P_FormDomination_prob_nonneg
-- name    : Formalism.FourierDecayAlt.P.FormDomination.prob_nonneg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:56:07.767242+00:00
-- url     : https://prove2.me/theorems/8677e2e2-9b08-4ba2-a6f4-8b7554fa17fe
-- title:
--   Form Domination: prob nonneg
-- statement:
--   The Form Domination construction uses the prob nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormDomination.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormDomination.lean#L48-L50

import Mathlib
import Definitions.hex_31.hex_97.Def_Formalism_HermitianCurvature_StatementTB
import Definitions.hex_5b.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormDomination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormDomination
open Finset Formalism.FourierDecayAlt.TB Formalism.FourierDecayAlt.TB.Data
open scoped ComplexOrder

theorem Formalism.FourierDecayAlt.P.FormDomination.prob_nonneg {α : Type} (S : Finset α) (θ g : α → ℝ) (hθ : IsProb S θ)
    (hg : ∀ a ∈ S, 0 ≤ g a) : 0 ≤ ∑ a ∈ S, θ a * g a := by sorry
