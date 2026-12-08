-- Prove2me | Theorems.hex_94.hex_a1.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_key_est
-- name    : PositivityTheory.jumpWindows.InverseDerivativeContinuity.key_est
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:13:50.82816+00:00
-- url     : https://prove2.me/theorems/94a18a6e-3c3e-52d3-9a3d-50dce45becd3
-- title:
--   Inverse Derivative Continuity: key est
-- statement:
--   The Inverse Derivative Continuity construction uses the key est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L134-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L134-L156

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

theorem PositivityTheory.jumpWindows.InverseDerivativeContinuity.key_est {f : GA E a → ℂ} (hf : f ∈ Sm E a) {K K2 : ℝ} (hK : 0 ≤ K) (hK2 : 0 ≤ K2)
    (hb1 : ∀ Z h, ‖lieD Z f h‖ ≤ K * ‖Z‖) (hb2 : ∀ Y Z h, ‖lieD Z (lieD Y f) h‖ ≤ K2 * ‖Y‖ * ‖Z‖)
    {c : ℝ} (hc : 0 < c) : ∃ δ > 0, ∀ g, ∀ M ∈ Metric.ball (oneL E a) δ,
      ‖chart f g M - chart f g (oneL E a) - fderiv ℝ (chart f g) (oneL E a) (M - oneL E a)‖ ≤
        c * ‖M - oneL E a‖ := by sorry
