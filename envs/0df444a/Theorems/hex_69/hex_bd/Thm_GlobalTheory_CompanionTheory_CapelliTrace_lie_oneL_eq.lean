-- Prove2me | Theorems.hex_69.hex_bd.Thm_GlobalTheory_CompanionTheory_CapelliTrace_lie_oneL_eq
-- name    : GlobalTheory.CompanionTheory.CapelliTrace.lie_oneL_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:26:06.680466+00:00
-- url     : https://prove2.me/theorems/69bd1888-f2ce-5843-8bbe-0805bb471594
-- title:
--   Capelli Trace: lie one L eq
-- statement:
--   The Capelli Trace construction uses the lie one L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieOneLMemZalg.lean#L121-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieOneLMemZalg.lean#L121-L133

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

theorem GlobalTheory.CompanionTheory.CapelliTrace.lie_oneL_eq : lie E a (oneL E a) = ∑ τ : E →+* ℂ, ∑ i, Eop τ i i := by sorry
