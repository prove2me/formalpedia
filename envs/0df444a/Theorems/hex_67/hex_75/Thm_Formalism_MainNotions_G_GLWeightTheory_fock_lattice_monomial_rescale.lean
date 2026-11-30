-- Prove2me | Theorems.hex_67.hex_75.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_monomial_rescale
-- name    : Formalism.MainNotions.G.GLWeightTheory.fock_lattice_monomial_rescale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:21.796104+00:00
-- url     : https://prove2.me/theorems/6775e6f2-2214-4d23-9f70-f48220e2673f
-- title:
--   GLWeight Theory: fock lattice monomial rescale
-- statement:
--   The GLWeight Theory construction uses the fock lattice monomial rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralPolyLinearMapClosed.lean#L103-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralPolyLinearMapClosed.lean#L103-L126

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.GLWeightTheory.fock_lattice_monomial_rescale {p : ℕ} (hV : ValuationProperties p O) {σ : Type} (m m' : σ →₀ ℕ) (c : KK O) (z : ℤ)
    (h : InBB (O := O) p (monomial m c))
    (hz : z = 0 ∨ padicValNat p (expFact m) ≤ 2 * padicValInt p z + padicValNat p (expFact m')) :
    InBB (O := O) p (monomial m' (c * (z : KK O))) := by sorry
