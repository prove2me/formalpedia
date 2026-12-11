-- Prove2me | Theorems.hex_be.hex_bc.Thm_GlobalTheory_FrobOrbit_cm_generator_sq_quadratic_eq
-- name    : GlobalTheory.FrobOrbit.cm_generator_sq_quadratic_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:07:29.42091+00:00
-- url     : https://prove2.me/theorems/bebcd7bc-82fc-5e45-93e3-288ad6359598
-- title:
--   Frob Orbit: cm generator sq quadratic eq
-- statement:
--   The Frob Orbit construction uses the cm generator sq quadratic eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitOfUnramifiedPrime.lean#L166-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitOfUnramifiedPrime.lean#L166-L174

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRing
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjEqNegOfSqEqNegNat
import Definitions.hex_4c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitOfUnramifiedPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.RefSum
open GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes (IsIntHom IsOrbit FrobOnType embX primeBelow SplitInK InertInK)
open GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters (HasChars)
open GlobalTheory.IndefiniteRowSideFullHecke.FactorDepthInertBounds (boundAll boundInert boundFine)
open GlobalTheory GlobalTheory.FrobOrbit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)

theorem GlobalTheory.FrobOrbit.cm_generator_sq_quadratic_eq : ∃ m : 𝓞 E, H.w0 ^ 2 = H.w0 - 2 * m := by sorry
