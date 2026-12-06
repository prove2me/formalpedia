-- Prove2me | Theorems.hex_bb.hex_e3.Thm_GlobalTheory_CompanionTheory_DualSm_invA_infGL
-- name    : GlobalTheory.CompanionTheory.DualSm.invA_infGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:22:59.402893+00:00
-- url     : https://prove2.me/theorems/bbe39395-4fc8-5f14-a856-297da482a5a0
-- title:
--   Dual Sm: inv A inf GL
-- statement:
--   The Dual Sm construction uses the inv A inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothConjugateInverseMem.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothConjugateInverseMem.lean#L21-L24

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec PositivityTheory.PRW.GKD GlobalTheory.ThetaPull GlobalTheory.SmGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualSm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.DualSm.invA_infGL (y : GL (Fin a) (Cinf E)) :
    invA E a (infGL E a y) = infGL E a (invT a (Cinf E) y) := by sorry
