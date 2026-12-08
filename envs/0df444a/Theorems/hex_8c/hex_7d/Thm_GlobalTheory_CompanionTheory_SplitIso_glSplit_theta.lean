-- Prove2me | Theorems.hex_8c.hex_7d.Thm_GlobalTheory_CompanionTheory_SplitIso_glSplit_theta
-- name    : GlobalTheory.CompanionTheory.SplitIso.glSplit_theta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:37:42.76249+00:00
-- url     : https://prove2.me/theorems/8c7d904a-cbed-5987-9183-feabf3a2a366
-- title:
--   Split Iso: gl Split theta
-- statement:
--   The Split Iso construction uses the gl Split theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairLocalAuxiliaryStatement.lean#L221-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairLocalAuxiliaryStatement.lean#L221-L228

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_3e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteConjugacyExists
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_ce.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G8FiniteAuxiliaryStatement
import Definitions.hex_b3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonInert
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatement
import Theorems.hex_00.hex_df.Thm_Formalism_UG_Final_SplitIso
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitIso
open GlobalTheory.SplitPts GlobalTheory.CompanionTheory.CjEx GlobalTheory.CompanionTheory.EulerV
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {v : PlF E}

theorem GlobalTheory.CompanionTheory.SplitIso.glSplit_theta (hC : CjEx) (n : ℕ) {w : Above v} (hs : IsSplitAt w.1) (g : GL (Fin n) (Av v)) :
    glSplit n w hs (thetaGL n (cjv v) g) =
      (thetaGL n (RingHom.id _) (glSplit n w hs g).2, thetaGL n (RingHom.id _) (glSplit n w hs g).1) := by sorry
