-- Prove2me | Theorems.hex_7b.hex_f7.Thm_GlobalTheory_T_num_cons_eq_mul_of_effective_divisor_supp_section
-- name    : GlobalTheory.T.num_cons_eq_mul_of_effective_divisor_supp_section
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:55:59.740347+00:00
-- url     : https://prove2.me/theorems/7bf7f4e3-1ad9-5f9b-b56a-02403bd89018
-- title:
--   T: num cons eq mul of effective divisor supp section
-- statement:
--   The T construction uses the num cons eq mul of effective divisor supp section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NumConsEqMulOfEffectiveDivisorSuppSectionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NumConsEqMulOfEffectiveDivisorSuppSectionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumConsEqMulOfEffectiveDivisorSuppSection
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_20.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumConsEqMulOfEffectiveDivisorSuppSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.num_cons_eq_mul_of_effective_divisor_supp_section : ∀ (F : Type) [Field F] (Y : Var F) (W : Dbl Y), W.Small → ∀ Θ : CartierDiv W.Z, Θ.Eff → (Θ.supp : Set W.Z) = Set.range W.δ → ∃ μ : ℤ, μ ≠ 0 ∧ ∀ y : Fin Y.dim → CartierDiv W.Z, letI := algebraΓOfHom (W.p₁ ≫ Y.str); W.num (Fin.cons Θ y : Fin (Y.dim + 1) → CartierDiv W.Z) = μ * interNumRed F (⟨closure {W.δ (genericPoint Y.X)}, isClosed_closure⟩ : Closeds W.Z) fun i => toLB (y i) := by sorry
