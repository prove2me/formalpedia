-- Prove2me | Theorems.hex_a3.hex_c1.Thm_GlobalTheory_T_weightedHomogeneousComponent_mem_of_GLSchemeSubmodule
-- name    : GlobalTheory.T.weightedHomogeneousComponent_mem_of_GLSchemeSubmodule
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:19.231134+00:00
-- url     : https://prove2.me/theorems/a3c12600-4020-578d-b901-b2be350f3aea
-- title:
--   T: weighted Homogeneous Component mem of GLScheme Submodule
-- statement:
--   The T construction uses the weighted Homogeneous Component mem of GLScheme Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightedHomogeneousComponentMemOfGLSchemeSubmoduStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightedHomogeneousComponentMemOfGLSchemeSubmoduStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedHomogeneousComponentMemOfGLSchemeSubmodu
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_49.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedHomogeneousComponentMemOfGLSchemeSubmoduStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weightedHomogeneousComponent_mem_of_GLSchemeSubmodule : ∀ (k : Type) [Field k] (N : ℕ) (lam : DomWeight N) (M : Submodule k (MvPolynomial (Fin N × Fin N) k)), GlobalTheory.Published.IsGLSubmodule k N lam M → ∀ μ : Fin N → ℕ, ∀ f ∈ M, weightedHomogeneousComponent (rowW N N) μ f ∈ M := by sorry
