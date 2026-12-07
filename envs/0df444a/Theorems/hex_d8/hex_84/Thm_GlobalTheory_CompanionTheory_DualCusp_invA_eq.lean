-- Prove2me | Theorems.hex_d8.hex_84.Thm_GlobalTheory_CompanionTheory_DualCusp_invA_eq
-- name    : GlobalTheory.CompanionTheory.DualCusp.invA_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:51.259161+00:00
-- url     : https://prove2.me/theorems/d884a1a9-d54f-50a8-af72-afa7969dc5e1
-- title:
--   Dual Cusp: inv A eq
-- statement:
--   The Dual Cusp construction uses the inv A eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormConjugateInverse.lean#L196-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormConjugateInverse.lean#L196-L204

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.DualCusp.invA_eq (g : GA E a) :
    invA E a g = (PhiU a (Ad E))⁻¹ * thetaGL a (RingHom.id (Ad E)) g * PhiU a (Ad E) := by sorry
