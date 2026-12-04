-- Prove2me | Theorems.hex_56.hex_4a.Thm_GlobalTheory_T_smoothVec_head_of_derivative_family
-- name    : GlobalTheory.T.smoothVec_head_of_derivative_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:03:51.577489+00:00
-- url     : https://prove2.me/theorems/564a5f4c-0961-5aed-9561-039f3ee36d03
-- title:
--   T: smooth Vec head of derivative family
-- statement:
--   The T construction uses the smooth Vec head of derivative family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamilyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamilyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamily
import Mathlib
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smoothVec_head_of_derivative_family : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ → ∀ v ∈ GlobalTheory.TypeSum.Fam ε σ, Formalism.L2.Theta.SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) σ (v []) := by sorry
