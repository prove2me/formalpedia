-- Prove2me | Theorems.hex_7c.hex_21.Thm_GlobalTheory_CompanionTheory_LocHypProof_locConds_split
-- name    : GlobalTheory.CompanionTheory.LocHypProof.locConds_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:22:11.133495+00:00
-- url     : https://prove2.me/theorems/7c21be48-886b-522d-af5b-1fa14f8eda12
-- title:
--   Loc Hyp Proof: loc Conds split
-- statement:
--   The Loc Hyp Proof construction uses the loc Conds split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHypothesesHold.lean#L184-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHypothesesHold.lean#L184-L211

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_01.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGoodReductionStatement
import Definitions.hex_3e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitAlmostEverywhereFactsStatement
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_e2.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConditionsOfEquivStatement
import Definitions.hex_0e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitConditionsOfEquivStatement
import Definitions.hex_d6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerIndexNeZeroStatement
import Definitions.hex_10.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedDoubleCosetsStatement
import Definitions.hex_a2.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartLeStatement
import Definitions.hex_d5.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartInProdStatement
import Definitions.hex_28.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonsplitPlacePairEquivStatement
import Definitions.hex_4d.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatementStatement
import Definitions.hex_4c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairInvolutionContinuousStatement
import Definitions.hex_5f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalElementIntegralAlmostAllStatement
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyOfSectionPlacesStatement
import Definitions.hex_2e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionMeetsAbovePlaceStatement
import Definitions.hex_b6.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCharpolySeparableOfEllipticStatement
import Definitions.hex_c4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceLocalElementStatement
import Definitions.hex_3d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHypothesesHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHypProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.LocHypProof.locConds_split (hC : CjEx) (hU : Unr E) {S : Set (Pl E)} (hS : IsSection S)
    {φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂) (δ₁ : GL (Fin a) E) (δ₂ : GL (Fin b) E)
    (he₁ : polE δ₁ ∈ Ell E a) (he₂ : polE δ₂ ∈ Ell E b) (v : PlF E) (w : Above v) (hw : w.1 ∈ S) (hs : IsSplitAt w.1) :
    LocConds (thv a b v) (Kv a b v) (pv a b v (ratF E a δ₁, ratF E b δ₂)) (fv S φ₁ φ₂ v) := by sorry
