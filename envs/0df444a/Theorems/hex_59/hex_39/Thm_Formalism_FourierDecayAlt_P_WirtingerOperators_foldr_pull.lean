-- Prove2me | Theorems.hex_59.hex_39.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_foldr_pull
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.foldr_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:12:29.903999+00:00
-- url     : https://prove2.me/theorems/593953f7-af9d-5cc0-be33-122bfb3cd9d9
-- title:
--   Wirtinger Operators: foldr pull
-- statement:
--   The Wirtinger Operators construction uses the foldr pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnlyOfParts.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZOnlyOfParts.lean#L73-L85

import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Definitions.hex_fa.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnlyOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {k r j : ℕ} (hj : j + 1 ≤ r) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.foldr_pull : ∀ (L₁ : List ((Q.Mx k r → E) → Q.Mx k r → E)) (L₂ : List ((MJ j → E) → MJ j → E)),
    List.Forall₂ (Rel (E := E) hj τ γ) L₁ L₂ →
    ∀ (f : Q.Mx k r → E) (Z : MJ j),
      (L₁.foldr (fun (T : (Q.Mx k r → E) → Q.Mx k r → E) (h : Q.Mx k r → E) => T h) f) (x0 k r j hj Z τ γ) =
      (L₂.foldr (fun (T : (MJ j → E) → MJ j → E) (h : MJ j → E) => T h) (fun Z' => f (x0 k r j hj Z' τ γ))) Z
  := by sorry
