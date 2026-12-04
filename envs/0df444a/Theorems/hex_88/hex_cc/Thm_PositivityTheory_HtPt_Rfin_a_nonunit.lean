-- Prove2me | Theorems.hex_88.hex_cc.Thm_PositivityTheory_HtPt_Rfin_a_nonunit
-- name    : PositivityTheory.HtPt.Rfin.a_nonunit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:11:02.526927+00:00
-- url     : https://prove2.me/theorems/88cc9333-eb93-4fd0-8719-e1a8e37815ba
-- title:
--   Rfin: a nonunit
-- statement:
--   The Rfin construction uses the a nonunit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ANonunit.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ANonunit.lean#L11-L12

import Definitions.hex_43.hex_f5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RomNonunit
import Mathlib
import Definitions.hex_aa.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterExists
import Definitions.hex_96.hex_bc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProdDigits
import Definitions.hex_50.hex_d8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ANonunit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rfin

theorem PositivityTheory.HtPt.Rfin.a_nonunit : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (K : Submodule F N) (t : N), t ∉ K → GenAF p AA.carrier K.toAddSubgroup → ∀ τ : MulChar F R, IsFund p τ → ∀ c' c : R, idealX AA.carrier K t τ = Ideal.span {c'} → idealX AA.carrier K t (τ ^ p) = Ideal.span {c} → v (algebraMap R C c') ^ p < v (algebraMap R C c) → c ∈ idealD p AA.carrier K t (τ ^ p) := by sorry
