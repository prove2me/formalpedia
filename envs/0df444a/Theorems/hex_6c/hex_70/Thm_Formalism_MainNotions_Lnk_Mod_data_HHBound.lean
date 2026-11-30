-- Prove2me | Theorems.hex_6c.hex_70.Thm_Formalism_MainNotions_Lnk_Mod_data_HHBound
-- name    : Formalism.MainNotions.Lnk.Mod.data_HHBound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:54:02.657464+00:00
-- url     : https://prove2.me/theorems/6c70b0d0-fc9b-558f-ab8d-36240058b285
-- title:
--   Mod: data HHBound
-- statement:
--   The Mod construction uses the data HHBound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L714-L728
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L714-L728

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x) (u0 : M.e.A)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
include hx

theorem Formalism.MainNotions.Lnk.Mod.data_HHBound (C : Consts) (hC : C.cHH = CH)
    (h : ∀ u0 : M.e.A, sFrame (Fm.D x (M.pt u0)).div.Nu (Fm.D x (M.pt u0)).div.h + (Fm.D x (M.pt u0)).div.RR.muMax ≤
      (Fm.L x (M.pt u0)).sc.x ^ CH * (Fm.L x (M.pt u0)).sc.b)
    (hd : ∀ u0 : M.e.A, (Fm.D x (M.pt u0)).div.RR.muMinDual = -(Fm.D x (M.pt u0)).div.RR.muMax) :
    (M.data N CH etaB eB ηv ev).HHBound C := by sorry
