-- Prove2me | Theorems.hex_99.hex_6f.Thm_GlobalTheory_CompanionTheory_FinTestTw_hasCompactSupport_finFn
-- name    : GlobalTheory.CompanionTheory.FinTestTw.hasCompactSupport_finFn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:43:15.273296+00:00
-- url     : https://prove2.me/theorems/996f78d3-200e-52a2-8552-116f623d40bf
-- title:
--   Fin Test Tw: has Compact Support fin Fn
-- statement:
--   The Fin Test Tw construction uses the has Compact Support fin Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPairProjection.lean#L147-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPairProjection.lean#L147-L199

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

theorem GlobalTheory.CompanionTheory.FinTestTw.hasCompactSupport_finFn {S : Set (Pl E)} (hS : IsSection S) {φ₁ φ₂ : Fam E a b} (h₁ : IsTestP φ₁)
    (h₂ : IsTestP φ₂) : HasCompactSupport (finFn S φ₁ φ₂) := by sorry
