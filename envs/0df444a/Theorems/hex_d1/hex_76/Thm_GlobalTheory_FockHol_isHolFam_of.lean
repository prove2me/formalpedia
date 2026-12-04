-- Prove2me | Theorems.hex_d1.hex_76.Thm_GlobalTheory_FockHol_isHolFam_of
-- name    : GlobalTheory.FockHol.isHolFam_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:00.162607+00:00
-- url     : https://prove2.me/theorems/d1769b24-bc34-5135-add2-8cd2c6b2479d
-- title:
--   Fock Hol: is Hol Fam of
-- statement:
--   The Fock Hol construction uses the is Hol Fam of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L169-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L169-L185

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
open GlobalTheory.Dec GlobalTheory.JointHarm Formalism.REAL
variable {m : ℕ} {ε : Fin m → Bool}
open scoped Classical

theorem GlobalTheory.FockHol.isHolFam_of {ι P : Type} [AddCommGroup P] [Module ℂ P] {ε : ι → Fin m → Bool}
    {B : P →ₗ⋆[ℂ] P →ₗ[ℂ] ℂ} {ϖ : (ι → Matrix (Fin m) (Fin m) ℂ) → Module.End ℂ P}
    (h0 : ∀ x, B x x = 0 → x = 0) (h1 : ϖ 1 = 1)
    (hm : ∀ a b, (∀ τ, a τ ∈ KC (ε τ)) → (∀ τ, b τ ∈ KC (ε τ)) → ϖ (a * b) = ϖ a * ϖ b)
    (ha : ∀ a, (∀ τ, a τ ∈ KC (ε τ)) → ∀ x y, B (ϖ a x) y = B x (ϖ (fun τ => (a τ)ᴴ) y))
    (hd : ∀ (a : (Fin m → Fin m → ℂ) → ι → Matrix (Fin m) (Fin m) ℂ) (z : Fin m → Fin m → ℂ),
      (∀ τ, a z τ ∈ KC (ε τ)) → (∀ τ, EntryDiff (fun w => a w τ) z) → ∀ x y,
        DifferentiableAt ℂ (fun w => B x (ϖ (a w) y)) z) :
    IsHolFam ε B ϖ := by sorry
