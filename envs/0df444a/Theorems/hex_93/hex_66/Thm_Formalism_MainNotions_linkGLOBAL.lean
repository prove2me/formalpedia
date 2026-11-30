-- Prove2me | Theorems.hex_93.hex_66.Thm_Formalism_MainNotions_linkGLOBAL
-- name    : Formalism.MainNotions.linkGLOBAL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:07:53.341577+00:00
-- url     : https://prove2.me/theorems/93666397-c95a-500f-839c-371298532477
-- title:
--   Main Notions: link GLOBAL
-- statement:
--   The Main Notions construction uses the link GLOBAL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1879-L1888
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1879-L1888

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.MainNotions.Lnk

theorem Formalism.MainNotions.linkGLOBAL {eps : ℝ} (Fm : FamP eps) (Cabs CH C0 eL : ℝ) (hCabs : 0 ≤ Cabs) (hCH : 0 ≤ CH) (heL : 0 ≤ eL)
    (hCount : CountF Fm) (hSM : SlopesMF Fm)
    (hSN : LinkG Fm → LinkMu Fm → SlopesNF Fm)
    (hNF : NuFullF Fm) (hRank : J.MuRank Fm) (hRR : RRRankF Fm)
    (hFr : ChosenProviso Fm C0 → ChosenCode Fm C0 CH → LinkS Fm C0 → LinkIRR Fm → LinkDIV Fm Cabs CH → FrameF Fm CH)
    (hLoss : ∀ Cb : ℝ, 0 < Cb → ChosenTT Fm → ChosenBad Fm Cb → LinkG Fm → LossF Fm eL)
    (hChar : CharF Fm) (hCov : Fm.CoverAll) :
    LinkGLOBAL Fm Cabs CH C0 Cabs eL := by sorry
