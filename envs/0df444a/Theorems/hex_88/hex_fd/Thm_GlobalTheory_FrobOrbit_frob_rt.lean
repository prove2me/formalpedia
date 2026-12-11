-- Prove2me | Theorems.hex_88.hex_fd.Thm_GlobalTheory_FrobOrbit_frob_rt
-- name    : GlobalTheory.FrobOrbit.frob_rt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:17:21.610824+00:00
-- url     : https://prove2.me/theorems/88fdf229-31d8-5a6a-a3a5-4cdb8a5716b3
-- title:
--   Frob Orbit: frob rt
-- statement:
--   The Frob Orbit construction uses the frob rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitOfUnramifiedPrime.lean#L176-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitOfUnramifiedPrime.lean#L176-L228

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRing
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjEqNegOfSqEqNegNat
import Definitions.hex_4c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitOfUnramifiedPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.FrobOrbit.frob_rt {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (ψ : (E →+* ℂ) → (𝓞 E →+* k))
    (hψ : ∀ σ σ' (a b : 𝓞 E), σ (a : E) = σ' (b : E) → ψ σ a = ψ σ' b) (σ σ' : E →+* ℂ)
    (h : ∀ a, ψ σ' a = ψ σ a ^ p) :
    (SplitInK H p → σ' (H.rt : E) = σ (H.rt : E)) ∧ (InertInK H p → σ' (H.rt : E) = -σ (H.rt : E)) := by sorry
