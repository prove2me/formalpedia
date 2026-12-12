-- Prove2me | Theorems.hex_91.hex_91.Thm_GlobalTheory_FacUpOdd_inPsi_conj_iff
-- name    : GlobalTheory.FacUpOdd.inPsi_conj_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:11:20.3785+00:00
-- url     : https://prove2.me/theorems/91911243-2f26-55c5-9766-9460e56e466e
-- title:
--   Fac Up Odd: in Psi conj iff
-- statement:
--   The Fac Up Odd construction uses the in Psi conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorDepthUpperBoundOddUnramifiedPrime.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorDepthUpperBoundOddUnramifiedPrime.lean#L22-L52

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_67.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStepCharactersOfColengthStatement
import Definitions.hex_e0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitOfUnramifiedPrimeStatement
import Definitions.hex_4f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorEigenspace
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UnramifiedCompanionChartCharacters
import Definitions.hex_40.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIntegralChartIntegralFramedPoint
import Definitions.hex_1a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorDepthUpperBoundOddUnramifiedPrime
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FacUpOdd
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.FacUpOdd.inPsi_conj_iff (H : Host E) (τ : E →+* ℂ) :
    InPsi H (ComplexEmbedding.conjugate τ) ↔ ¬ InPsi H τ := by sorry
