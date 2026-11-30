-- Prove2me | Theorems.hex_64.hex_57.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_lattice_finite_spanning_holds
-- name    : Formalism.MainNotions.G.GLWeightTheory.fock_lattice_finite_spanning_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:51.550361+00:00
-- url     : https://prove2.me/theorems/64576151-a4df-509f-8884-bec74e20f169
-- title:
--   GLWeight Theory: fock lattice finite spanning holds
-- statement:
--   The GLWeight Theory construction uses the fock lattice finite spanning holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MultidegreePartFinitelyGenerated.lean#L110-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MultidegreePartFinitelyGenerated.lean#L110-L155

import Definitions.hex_55.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerMonomialExpansion
import Definitions.hex_b1.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MultidegreePartFinitelyGenerated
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

theorem Formalism.MainNotions.G.GLWeightTheory.fock_lattice_finite_spanning_holds {p : ℕ} (hp : p.Prime) (S0 : UniformizedDVR p O) (hV : ValuationProperties p O) : FockLatticeFiniteSpanning p O := by sorry
