-- Prove2me | Theorems.hex_c8.hex_6b.Thm_GlobalTheory_FlagPush_linForm_eq_of_antisymm_eq
-- name    : GlobalTheory.FlagPush.linForm_eq_of_antisymm_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:06:44.00148+00:00
-- url     : https://prove2.me/theorems/c86b321f-4ecc-5e81-910b-b5354e9b6cb2
-- title:
--   Flag Push: lin Form eq of antisymm eq
-- statement:
--   The Flag Push construction uses the lin Form eq of antisymm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearFormEqOfWeylAntisymmetrizationEq.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearFormEqOfWeylAntisymmetrizationEq.lean#L11-L28

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_7f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormAlternatingOfAdjacentSwapBlocksStatement
import Definitions.hex_e4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormEqOfWeylAntisymmetrizationEq
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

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
open GlobalTheory GlobalTheory.FlagPush

theorem GlobalTheory.FlagPush.linForm_eq_of_antisymm_eq : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (L : MvPolynomial (Root m) ℝ →ₗ[ℝ] ℝ), (∀ (τ : ι) (a b : Fin (m τ)), (b : ℕ) = a + 1 → ∀ Q, L (rename (Equiv.swap (⟨τ, a⟩ : Root m) ⟨τ, b⟩) Q) = - L Q) → ∀ Q Q' : MvPolynomial (Root m) ℝ, antisymm Q = antisymm Q' → L Q = L Q' := by sorry
