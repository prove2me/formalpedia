-- Prove2me | Theorems.hex_5c.hex_8f.Thm_PositivityTheory_RL_eq_exp_of_hasDerivAt
-- name    : PositivityTheory.RL.eq_exp_of_hasDerivAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:39:37.772252+00:00
-- url     : https://prove2.me/theorems/5c8fccc7-cae5-5305-be9e-be55984e6ffb
-- title:
--   RL: eq exp of has Deriv At
-- statement:
--   The RL construction uses the eq exp of has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLines.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLines.lean#L54-L71

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem PositivityTheory.RL.eq_exp_of_hasDerivAt (A : ℝ → 𝔸) (h0 : A 0 = 1) (hm : ∀ s t, A (s + t) = A s * A t) {Y : 𝔸}
    (hY : HasDerivAt A Y 0) (t : ℝ) : A t = NormedSpace.exp (t • Y) := by sorry
