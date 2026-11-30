-- Prove2me | Theorems.hex_90.hex_c3.Thm_Formalism_MainNotions_G_GLWeightTheory_diagonal_derivation_monomial
-- name    : Formalism.MainNotions.G.GLWeightTheory.diagonal_derivation_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:30:40.789223+00:00
-- url     : https://prove2.me/theorems/90c3515d-5909-5f68-9315-f819e101a674
-- title:
--   GLWeight Theory: diagonal derivation monomial
-- statement:
--   The GLWeight Theory construction uses the diagonal derivation monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialMemWeightSpaceIff.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialMemWeightSpaceIff.lean#L22-L29

import Definitions.hex_2d.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GlOperatorPreservesMultidegree
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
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

theorem Formalism.MainNotions.G.GLWeightTheory.diagonal_derivation_monomial (LL : Letters ι) (S : Set ι) (a : Fin n) (m : ι × Fin n →₀ ℕ) (c : K) :
    glDerivation K LL S a a (monomial m c) = monomial m (((wtS LL S m a : ℤ) : K) * c) := by sorry
