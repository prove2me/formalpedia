-- Prove2me | Theorems.hex_c4.hex_20.Thm_GlobalTheory_DetPowContent_cast_intCoeff
-- name    : GlobalTheory.DetPowContent.cast_intCoeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T16:00:22.554648+00:00
-- url     : https://prove2.me/theorems/c42032c9-fcfb-5cff-b43f-cb12f1ccbdb1
-- title:
--   Det Pow Content: cast int Coeff
-- statement:
--   The Det Pow Content construction uses the cast int Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerContentDetPowDependsOnPIK.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerContentDetPowDependsOnPIK.lean#L17-L20

import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_6f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixVariablesDeterminantPowMonomialShape
import Definitions.hex_d0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddValuationNatCastEqPadicValNat
import Definitions.hex_c2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerContentDetPowDependsOnPIK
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
open GlobalTheory GlobalTheory.DetPowContent
open GlobalTheory.DetPowShape

theorem GlobalTheory.DetPowContent.cast_intCoeff (C : Type) [Field C] (i k : ℕ) (α : (Σ _ : Fin i, Fin i) →₀ ℕ) :
    ((intCoeff i k α : ℤ) : C) = (detPow C i k).coeff α * GlobalTheory.FGDepth.mfact α := by sorry
