-- Prove2me | Theorems.hex_c0.hex_ba.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_pderiv_adjoint_mul
-- name    : Formalism.MainNotions.G.GLWeightTheory.fock_pderiv_adjoint_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:39:59.030484+00:00
-- url     : https://prove2.me/theorems/c0ba22a5-7783-4607-8c05-bcdd4acaa459
-- title:
--   GLWeight Theory: fock pderiv adjoint mul
-- statement:
--   The GLWeight Theory construction uses the fock pderiv adjoint mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExponentFactorialAddSingleOne.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExponentFactorialAddSingleOne.lean#L99-L101

import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.fock_pderiv_adjoint_mul {σ : Type} [Fintype σ] (v : σ) (F G : MvPolynomial σ K) :
    fock (pderiv v F) G = fock F (X v * G) := by sorry
