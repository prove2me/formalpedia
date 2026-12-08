-- Prove2me | Theorems.hex_d4.hex_b9.Thm_GlobalTheory_CompanionTheory_LocHypProof_unitConds_split
-- name    : GlobalTheory.CompanionTheory.LocHypProof.unitConds_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:23:48.349495+00:00
-- url     : https://prove2.me/theorems/d4b95a15-bb52-535e-818f-ad655ad3d9bd
-- title:
--   Loc Hyp Proof: unit Conds split
-- statement:
--   The Loc Hyp Proof construction uses the unit Conds split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHypothesesHold.lean#L241-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHypothesesHold.lean#L241-L269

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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem GlobalTheory.CompanionTheory.LocHypProof.unitConds_split (hC : CjEx) {S : Set (Pl E)} (hS : IsSection S)
    {φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ} (δ₁ : GL (Fin a) E) (δ₂ : GL (Fin b) E) (v : PlF E) (w : Above v)
    (hw : w.1 ∈ S) (hs : IsSplitAt w.1) (hφ₁ : φ₁ w.1 = (K2 a b w.1 : Set (GLw a w.1 × GLw b w.1)).indicator 1)
    (hφ₂ : φ₂ w.1 = (K2 a b w.1 : Set (GLw a w.1 × GLw b w.1)).indicator 1)
    (hd : (ratW a w.1 δ₁, ratW b w.1 δ₂) ∈ K2 (E := E) a b w.1)
    (hd' : (ratW a w.1 (GeneralLinearGroup.map (IsCMField.complexConj E).toRingEquiv.toRingHom δ₁),
      ratW b w.1 (GeneralLinearGroup.map (IsCMField.complexConj E).toRingEquiv.toRingHom δ₂)) ∈ K2 (E := E) a b w.1)
    (hy : (∀ g : GLw a w.1 × GLw b w.1, g⁻¹ * (locEl a w.1 δ₁, locEl b w.1 δ₂) * ((thL a w.1).prodMap (thL b w.1)) g ∈ K2 (E := E) a b w.1 →
        ∃ t ∈ twCent ((thL a w.1).prodMap (thL b w.1)) (locEl a w.1 δ₁, locEl b w.1 δ₂), t⁻¹ * g ∈ K2 (E := E) a b w.1) ∧
      cptPart (twCent ((thL a w.1).prodMap (thL b w.1)) (locEl a w.1 δ₁, locEl b w.1 δ₂)) ≤ K2 (E := E) a b w.1) :
    UnitConds (thv a b v) (Kv a b v) (pv a b v (ratF E a δ₁, ratF E b δ₂)) (fv S φ₁ φ₂ v) := by sorry
