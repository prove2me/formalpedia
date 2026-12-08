-- Prove2me | Theorems.hex_c8.hex_15.Thm_GlobalTheory_CompanionTheory_FinTestTw_factors_ne_zero
-- name    : GlobalTheory.CompanionTheory.FinTestTw.factors_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:43:15.097846+00:00
-- url     : https://prove2.me/theorems/c815eb41-9f0c-5be4-9f04-778d1727e3d5
-- title:
--   Fin Test Tw: factors ne zero
-- statement:
--   The Fin Test Tw construction uses the factors ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPairProjection.lean#L118-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPairProjection.lean#L118-L140

import Mathlib
import Definitions.hex_88.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FinConv
import Definitions.hex_10.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLevelFacts
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_91.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartRestrictedProductIffForall
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocGLMemKglob
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinTestTw
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.FC GlobalTheory.CompanionTheory.FinLevelTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}

theorem GlobalTheory.CompanionTheory.FinTestTw.factors_ne_zero {S : Set (Pl E)} {φ₁ φ₂ : Fam E a b} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂) {y : Gf E a b}
    (hy : finFn S φ₁ φ₂ y ≠ 0) (w : Pl E) (hw : w ∈ S) :
    φ₁ w (atW w y) ≠ 0 ∧ (IsSplitAt w → φ₂ w (atW w (thP E a b y)) ≠ 0) := by sorry
