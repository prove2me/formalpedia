-- Prove2me | Theorems.hex_cd.hex_53.Thm_GlobalTheory_PD_ResEv_chart0
-- name    : GlobalTheory.PD.ResEv.chart0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:00:32.997335+00:00
-- url     : https://prove2.me/theorems/cd534578-535b-5ea2-bddd-c93d77182831
-- title:
--   Res Ev: chart0
-- statement:
--   The Res Ev construction uses the chart0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LaurentConstantTermEqEvalOriginChart.lean#L67-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LaurentConstantTermEqEvalOriginChart.lean#L67-L90

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_34.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LaurentConstantTermEqEvalOriginChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
noncomputable section
open MvPolynomial

theorem GlobalTheory.PD.ResEv.chart0 : ∀ (k : Type) [Field k] (F : Type) [Field F] [Algebra k F] (d : ℕ) (x : Fin (d + 1) → F), IsPd k x → ∀ ρ : F →ₗ[k] k, IsRes k x ρ → ∃ ev : rA k x {0} →ₐ[k] k, (∀ a : rA k x {0}, ρ a = ev a) ∧ RingHom.ker ev = Ideal.span (Set.range fun j : Fin d => (⟨x j.succ / x 0, Algebra.subset_adjoin ⟨0, Finset.mem_singleton_self 0, j.succ, rfl⟩⟩ : rA k x {0})) := by sorry
