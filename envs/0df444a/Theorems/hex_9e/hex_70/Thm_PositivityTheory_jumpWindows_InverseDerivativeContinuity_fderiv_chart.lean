-- Prove2me | Theorems.hex_9e.hex_70.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_fderiv_chart
-- name    : PositivityTheory.jumpWindows.InverseDerivativeContinuity.fderiv_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:11:45.581605+00:00
-- url     : https://prove2.me/theorems/9e700e13-653d-5801-ba76-62f0b52336f5
-- title:
--   Inverse Derivative Continuity: fderiv chart
-- statement:
--   The Inverse Derivative Continuity construction uses the fderiv chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L74-L81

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

theorem PositivityTheory.jumpWindows.InverseDerivativeContinuity.fderiv_chart {f : GA E a → ℂ} (hf : f ∈ Sm E a) (g : GA E a) {x : Lie E a} (hx : x ∈ invSet E a)
    (Y : Lie E a) : fderiv ℝ (chart f g) x Y = chart (lieD (toL ((Matrix.of x)⁻¹ * Matrix.of Y)) f) g x := by sorry
