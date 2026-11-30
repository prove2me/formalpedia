-- Prove2me | Theorems.hex_63.hex_0b.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_polynomials_enveloping_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.integral_polynomials_enveloping_stable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:57:56.225843+00:00
-- url     : https://prove2.me/theorems/630bf629-2f73-54ec-a2d3-cd6c63aa508b
-- title:
--   GLWeight Theory: integral polynomials enveloping stable
-- statement:
--   The GLWeight Theory construction uses the integral polynomials enveloping stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralPolynomialsEnvelopingStable.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralPolynomialsEnvelopingStable.lean#L22-L27

import Definitions.hex_0f.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialIsotypicLatticeOfParts
import Definitions.hex_e7.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_b1.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MultidegreePartFinitelyGenerated
import Definitions.hex_dc.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
import Definitions.hex_03.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolynomialsEnvelopingStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.integral_polynomials_enveloping_stable (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S0 : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (n : ℕ) (ι : Type) [Fintype ι] (LL : Letters ι) (S : Set ι) :
    PolUZStable LL S (IntPol O (ι × Fin n)) ∧
      ∀ u ∈ polUZgens (KK O) LL S, ∀ F : MvPolynomial (ι × Fin n) (KK O),
        InBB (O := O) p F → InBB (O := O) p (u F) := by sorry
