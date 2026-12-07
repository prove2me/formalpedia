-- Prove2me | Theorems.hex_b5.hex_0f.Thm_GlobalTheory_CharDepth_nuLocC_le_over_two
-- name    : GlobalTheory.CharDepth.nuLocC_le_over_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T21:19:10.562494+00:00
-- url     : https://prove2.me/theorems/b50fa3d5-b3fb-502c-81ca-313e47a82322
-- title:
--   Char Depth: nu Loc C le over two
-- statement:
--   The Char Depth construction uses the nu Loc C le over two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartDepthLeResidueCharTwo.lean#L32-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartDepthLeResidueCharTwo.lean#L32-L112

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_7d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_VVAlgebraMapNonnegDvr
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSplitPlacesConjStable
import Definitions.hex_78.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartColengthBoundPrimeTwoStatement
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartDepthLeOfCharacterFlagsStatement
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegersStatement
import Definitions.hex_67.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVRStatement
import Definitions.hex_b3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFlagCharactersLeadingMinorsColengthStatement
import Definitions.hex_00.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersLeadingMinorsGeHodgeTateStatement
import Definitions.hex_86.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HodgeTateInclusionIntegralChartStatement
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRingStatement
import Definitions.hex_d7.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDepthLeResidueCharTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CharDepth

theorem GlobalTheory.CharDepth.nuLocC_le_over_two : ∀ (p : ℕ) [Fact p.Prime], AvFSt p → HTFSt p → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y), y.IsAlg → ¬ IsUnit ((p : ℕ) : T.V) → UpperTheory.Depth.SplitAt H.d p → ∀ (f : ℕ) (vd : ℝ), 0 ≤ vd → UpperTheory.Depth.SplitPlaces p H f vd → ∀ (e k n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ), 0 < e → DomW Dw a → Fintype.card (Lt1 Dw) ≤ n → ∀ Ap : ℝ, 0 ≤ Ap → (∀ τ, InPsi H τ → (a (τ, 0) : ℝ) ≤ Ap) → (open Classical in nuLocC Ch e k a n ≤ (((vV T.V ((p : ℕ) : T.Fr) : ℝ) / (e : ℝ) * ((f : ℝ) * Dw.q * (1 + vd / 2) * Ap + Dw.q * ∑ τ ∈ Finset.univ.filter (fun τ => ¬ InPsi H τ), (a (τ, 0) : ℝ)) : ℝ) : EReal)) := by sorry
