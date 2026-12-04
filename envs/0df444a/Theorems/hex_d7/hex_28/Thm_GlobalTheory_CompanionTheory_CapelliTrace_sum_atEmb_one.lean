-- Prove2me | Theorems.hex_d7.hex_28.Thm_GlobalTheory_CompanionTheory_CapelliTrace_sum_atEmb_one
-- name    : GlobalTheory.CompanionTheory.CapelliTrace.sum_atEmb_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:25.214651+00:00
-- url     : https://prove2.me/theorems/d72803a8-f7b3-5238-8245-15e4d400b6c2
-- title:
--   Capelli Trace: sum at Emb one
-- statement:
--   The Capelli Trace construction uses the sum at Emb one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieOneLMemZalg.lean#L90-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieOneLMemZalg.lean#L90-L102

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_97.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOneLMemZalg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Polynomial Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapelliTrace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.CapelliTrace.sum_atEmb_one : ∑ τ : E →+* ℂ, atEmb τ 1 = (2 : Cinf E) := by sorry
