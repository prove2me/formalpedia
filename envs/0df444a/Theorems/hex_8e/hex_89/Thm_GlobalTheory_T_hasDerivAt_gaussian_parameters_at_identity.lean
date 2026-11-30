-- Prove2me | Theorems.hex_8e.hex_89.Thm_GlobalTheory_T_hasDerivAt_gaussian_parameters_at_identity
-- name    : GlobalTheory.T.hasDerivAt_gaussian_parameters_at_identity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:12.126425+00:00
-- url     : https://prove2.me/theorems/8e89fb85-591c-5b4d-a90c-efaef1c54bbc
-- title:
--   T: has Deriv At gaussian parameters at identity
-- statement:
--   The T construction uses the has Deriv At gaussian parameters at identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDerivAtGaussianParametersAtIdentityStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDerivAtGaussianParametersAtIdentityStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ff.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtGaussianParametersAtIdentity
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_3b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtGaussianParametersAtIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasDerivAt_gaussian_parameters_at_identity : ∀ (P Q : ℕ) (A : Matrix (Fin P) (Fin Q) ℂ) (x : Ix P Q → ℂ) (Z : Mat P Q) (g g' : ℝ → Mat P Q), g 0 = 1 → g' 0 = 1 → (∀ a b, HasDerivAt (fun t => g t a b) (Z a b) 0) → (∀ a b, HasDerivAt (fun t => g' t a b) (-Z a b) 0) → (∀ i j, HasDerivAt (fun t => matA (g t * baseY A) i j) (dA Z A i j) 0) ∧ (∀ l, HasDerivAt (fun t => linX (g t * baseY A) (g t *ᵥ baseV x) (baseF x ᵥ* g' t) l) (dX Z A x l) 0) ∧ HasDerivAt (fun t => scal (g t * baseY A) (g t *ᵥ baseV x) (baseF x ᵥ* g' t)) (dS Z A x) 0 := by sorry
