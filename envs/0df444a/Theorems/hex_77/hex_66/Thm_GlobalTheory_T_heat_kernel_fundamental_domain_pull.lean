-- Prove2me | Theorems.hex_77.hex_66.Thm_GlobalTheory_T_heat_kernel_fundamental_domain_pull
-- name    : GlobalTheory.T.heat_kernel_fundamental_domain_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:59.044403+00:00
-- url     : https://prove2.me/theorems/7766ba9d-017e-598e-9e2e-137408e0e3e7
-- title:
--   T: heat kernel fundamental domain pull
-- statement:
--   The T construction uses the heat kernel fundamental domain pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPullStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPullStatement.lean#L10-L11

import Mathlib
import Definitions.hex_1a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPull
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_d8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPullStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heat_kernel_fundamental_domain_pull : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ}, IsDatum B τ M j h → ∀ (β : Fin n → E) (a : Fin n → ℂ) {b : E}, b ∈ B → ∀ (u : ℝ) (D : Set (Fl g)), IsAddFundamentalDomain M D volume → ∀ (K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (n + n + g) →L[ℂ] Ext (n + n + g)), IsHeatKernel τ M j h β b u D K → IsHeatKernel τ M j h ![∑ i, a i • β i] b u D fun t z z' => pullOp a (K t z z') := by sorry
