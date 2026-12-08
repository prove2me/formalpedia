-- Prove2me | Theorems.hex_65.hex_9c.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_lip
-- name    : PositivityTheory.jumpWindows.InverseDerivativeContinuity.lip
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:12:35.367579+00:00
-- url     : https://prove2.me/theorems/659c4a63-6a74-5ece-bb8c-f2ee9c982bb2
-- title:
--   Inverse Derivative Continuity: lip
-- statement:
--   The Inverse Derivative Continuity construction uses the lip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L93-L103

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.InverseDerivativeContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem PositivityTheory.jumpWindows.InverseDerivativeContinuity.lip {f : GA E a → ℂ} (hf : f ∈ Sm E a) {K Q r : ℝ} (hK : 0 ≤ K)
    (hb : ∀ Z h, ‖lieD Z f h‖ ≤ K * ‖Z‖) (hr : Metric.ball (oneL E a) r ⊆ invSet E a)
    (hQ : ∀ x ∈ Metric.ball (oneL E a) r, ‖invL x‖ ≤ Q) (g : GA E a)
    {x : Lie E a} (hx : x ∈ Metric.ball (oneL E a) r) :
    ‖chart f g x - f g‖ ≤ K * (a * Q) * ‖x - oneL E a‖ := by sorry
