-- Prove2me | Theorems.hex_ce.hex_06.Thm_CompanionTheory_WaveGrid_kDecay_of_gap
-- name    : CompanionTheory.WaveGrid.kDecay_of_gap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:56:07.361261+00:00
-- url     : https://prove2.me/theorems/ce06ad9d-9ebc-51b6-848e-3ee792f20e14
-- title:
--   Wave Grid: k Decay of gap
-- statement:
--   The Wave Grid construction uses the k Decay of gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/KDecayOfGap.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/KDecayOfGap.lean#L25-L29

import Definitions.hex_0c.hex_c6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_AsmDiff
import Definitions.hex_1b.hex_d6.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_GridsText
import Definitions.hex_bf.hex_08.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimBdSh
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Theorems.hex_bb.hex_66.Thm_CompanionTheory_LimBd_Main_eigStr_of_steps
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants
open CompanionTheory.LimBd.Main (GfPoly SpanPow CoefSmooth CoefCC CoefEig PhZero BetaInfZero ZuckT ZuckDualT Box KDecay
  eigStr_of_steps)
open CompanionTheory.WaveGrid.Coef

theorem CompanionTheory.WaveGrid.kDecay_of_gap {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} (hZ : ZuckT t) (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool)
    {X d h : ℝ} (hX : 0 ≤ X) (hd : 0 ≤ d) (hh : t _ ε + X + 3 * d + 1 < h) : KDecay k r ε (X + d) (h - 2 * d) := by sorry
