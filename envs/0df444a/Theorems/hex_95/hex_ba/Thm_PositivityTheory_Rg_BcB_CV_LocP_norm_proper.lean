-- Prove2me | Theorems.hex_95.hex_ba.Thm_PositivityTheory_Rg_BcB_CV_LocP_norm_proper
-- name    : PositivityTheory.Rg.BcB.CV.LocP.norm_proper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:57.91888+00:00
-- url     : https://prove2.me/theorems/95bab736-eba7-5127-8d3a-5028abd5d7a8
-- title:
--   Loc P: norm proper
-- statement:
--   The Loc P construction uses the norm proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/IsCompactEntryBall.lean#L198-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/IsCompactEntryBall.lean#L198-L242

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompact
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_0e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsCompactEntryBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocP
variable {n : ℕ}

theorem PositivityTheory.Rg.BcB.CV.LocP.norm_proper (d : GL (Fin n) ℂ) (hd : (d * thetaR (starRingEnd ℂ) n d).val.charpoly.Separable)
    (C : Set (GL (Fin n) ℂ)) (hC : IsCompact C) :
    ∃ D : Set (GL (Fin n) ℂ), IsCompact D ∧ ∀ z : GL (Fin n) ℂ,
      z * (d * thetaR (starRingEnd ℂ) n d) = (d * thetaR (starRingEnd ℂ) n d) * z →
      twConj (thetaR (starRingEnd ℂ) n) z d ∈ C →
      ∃ t ∈ twCent (thetaR (starRingEnd ℂ) n) d, ∃ e ∈ D, z = t * e := by sorry
