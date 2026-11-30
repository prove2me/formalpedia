-- Prove2me | Theorems.hex_6a.hex_42.Thm_PositivityTheory_HtPt_Rd_a_nonunit_of
-- name    : PositivityTheory.HtPt.Rd.a_nonunit_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:04:47.205625+00:00
-- url     : https://prove2.me/theorems/6a42bc72-5462-5991-bcac-184d07a186b6
-- title:
--   Rd: a nonunit of
-- statement:
--   The Rd construction uses the a nonunit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdNonunit.lean#L90-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdNonunit.lean#L90-L154

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c1.hex_dc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PowCongr
import Definitions.hex_aa.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdBase
import Definitions.hex_49.hex_94.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalCharacterStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigenStatement
import Definitions.hex_1e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusProductStatement
import Definitions.hex_8e.hex_57.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdNonunit
import Theorems.hex_b2.hex_f9.Thm_GlobalTheory_CompanionTheory_Relay_fundamental_ideal_frobenius_product
import Theorems.hex_3b.hex_68.Thm_GlobalTheory_T_fundamental_ideal_frobenius_product
import Theorems.hex_da.hex_ea.Thm_GlobalTheory_T_stable_hopf_order_fundamental_character
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_T_stable_hopf_order_subgroup_translation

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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd

theorem PositivityTheory.HtPt.Rd.a_nonunit_of (hproj : type_of% @GlobalTheory.T.stable_hopf_order_fundamental_character) (hstep : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_translation)
    (hom : type_of% @GlobalTheory.T.fundamental_ideal_frobenius_product) : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (K : Submodule F N) (t : N), t ∉ K → GenAF p AA.carrier K.toAddSubgroup → ∀ τ : MulChar F R, IsFund p τ → ∀ c' c : R, idealX AA.carrier K t τ = Ideal.span {c'} → idealX AA.carrier K t (τ ^ p) = Ideal.span {c} → v (algebraMap R C c') ^ p < v (algebraMap R C c) → c ∈ idealD p AA.carrier K t (τ ^ p) := by sorry
