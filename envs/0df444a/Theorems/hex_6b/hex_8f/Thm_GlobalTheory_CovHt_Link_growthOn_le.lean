-- Prove2me | Theorems.hex_6b.hex_8f.Thm_GlobalTheory_CovHt_Link_growthOn_le
-- name    : GlobalTheory.CovHt.Link.growthOn_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T07:44:34.182498+00:00
-- url     : https://prove2.me/theorems/6b8f7a88-1485-5e97-9ecc-b879d896c28e
-- title:
--   Link: growth On le
-- statement:
--   The Link construction uses the growth On le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SourceStatementOfSlope.lean#L159-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SourceStatementOfSlope.lean#L159-L172

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSetupCore
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BudgetOfSizeAndWeight
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBoundOfHeightPrintsStatement
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHeightBoundOfLatticeBoundStatement
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_66.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimes
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_01.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionExtendsComponentStatement
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSectionsStatement
import Definitions.hex_be.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomNormSqEqInfiniteSqStatement
import Definitions.hex_a5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionValuationBoundPrimeStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightValuationLeRecursiveStatement
import Definitions.hex_fb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVolumeLeCountStatement
import Definitions.hex_09.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidalStatement
import Definitions.hex_d3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteNormSqExponentialBoundStatement
import Definitions.hex_06.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormBoundedMbarStatement
import Definitions.hex_5a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSemipositiveNefSmallRStatement
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOfSemipositiveFibrewiseStatement
import Definitions.hex_01.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersectionStatement
import Definitions.hex_df.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefSectionGrowthLeIntersectionStatement
import Definitions.hex_85.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBoundStatement
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SourceStatementOfSlope
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_Mem_Top_EvG_inter
import Theorems.hex_20.hex_be.Thm_GlobalTheory_Mem_Top_LgOn_inter
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_1a.hex_5c.Thm_P2M_GlobalTheory_Mem_Top_large__inter_5dff088e728b
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} {Φ : s.Flag}

theorem GlobalTheory.CovHt.Link.growthOn_le (hP : Hypotheses2) (L : CmList A) {k : s.Comp} {Z : Comp s.Xo κ.c} (hZ : Over Φ k Z)
    {u : AllWt.Weight S.Dw} (hu : ∀ τ, Antitone (u τ)) (hn : (Φ.C k).Y.nef ((Φ.C k).Lw u)) :
    growthOn (unf s) Z (wtOf S.Dw u 0) ≤ ENNReal.ofReal ((Φ.C k).Y.inter fun _ => (Φ.C k).Lw u : ℝ) := by sorry
