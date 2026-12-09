-- Prove2me | Theorems.hex_78.hex_28.Thm_GlobalTheory_HypPair_linOm_impl
-- name    : GlobalTheory.HypPair.linOm_impl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:11:58.177585+00:00
-- url     : https://prove2.me/theorems/782805b1-2140-5ef9-8508-14d1f44b6518
-- title:
--   Hyp Pair: lin Om impl
-- statement:
--   The Hyp Pair construction uses the lin Om impl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L328-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L328-L340

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.LinPair MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.HypPair
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E} {δ : E}
omit [Invertible (2 : k)]

theorem GlobalTheory.HypPair.linOm_impl [Invertible (2 : k)] (ψ : AddChar k ℂ) (e : (Fin 2 → E) ≃ₗ[k] (Fin 4 → k))
    (co : Darboux (symp c 1 (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) E) (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) E)) (Fin 4))
    (hco : ∀ x, (co.e x).1 = e (x 0) ∧ ∀ u, e u ⬝ᵥ (co.e x).2 = trB c u (x 1))
    (h : UG c (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) E)) (w : Matrix (Fin 2) (Fin 2) E) (φ : (Fin 4 → k) → ℂ) :
    linOm e _ h (co.rho ψ w φ) = co.rho ψ (actB c h w) (linOm e _ h φ) := by sorry
