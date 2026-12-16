-- Prove2me | Theorems.hex_70.hex_ea.Thm_P2M_GlobalTheory_DetPowContent_mem_support_iff__46a3daee797b
-- name    : P2M_GlobalTheory_DetPowContent_mem_support_iff__46a3daee797b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:07:11.629875+00:00
-- url     : https://prove2.me/theorems/70ea246d-2df5-515d-8004-c1320e61e0f9
-- title:
--   P2 M Global Theory Det Pow Content mem support iff  46a3daee797b: P2 M Global Theory Det Pow Content mem support iff  46a3daee797b
-- statement:
--   The P2 M Global Theory Det Pow Content mem support iff  46a3daee797b construction uses the P2 M Global Theory Det Pow Content mem support iff  46a3daee797b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerContentDetPowDependsOnPIK.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerContentDetPowDependsOnPIK.lean#L22-L26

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

theorem P2M_GlobalTheory_DetPowContent_mem_support_iff__46a3daee797b (C : Type) [Field C] [CharZero C] (i k : ℕ) (α) :
    α ∈ (detPow C i k).support ↔ α ∈ (detZ i ^ k).support := by sorry

alias «GlobalTheory».«DetPowContent».«mem_support_iff'» := P2M_GlobalTheory_DetPowContent_mem_support_iff__46a3daee797b
