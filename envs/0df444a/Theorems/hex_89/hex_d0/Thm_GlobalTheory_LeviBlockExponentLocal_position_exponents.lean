-- Prove2me | Theorems.hex_89.hex_d0.Thm_GlobalTheory_LeviBlockExponentLocal_position_exponents
-- name    : GlobalTheory.LeviBlockExponentLocal.position_exponents
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:29:41.446537+00:00
-- url     : https://prove2.me/theorems/89d0a0ac-604d-5c91-93db-204b51c91293
-- title:
--   Levi Block Exponent Local: position exponents
-- statement:
--   The Levi Block Exponent Local construction uses the position exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCharacterExponentList.lean#L14-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCharacterExponentList.lean#L14-L63

import Mathlib
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_be.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterSlotExistsStatement
import Definitions.hex_78.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterExponentList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
set_option maxHeartbeats 1000000

theorem GlobalTheory.LeviBlockExponentLocal.position_exponents : GlobalTheory.Published.GeometricLemmaFiltration → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (N i : ℕ) (hi : i + 1 ≤ N) (b : Fin 2 → ℕ) (hb : b 0 + b 1 = N) (χ : Fin 2 → kˣ →* ℂˣ),
    (∀ j, IsSmoothChar (χ j)) → (∀ j y, ‖((χ j y : ℂˣ) : ℂ)‖ = 1) → ∀ ϖ : kˣ, ∃ L : List ℂ,
      (∀ c ∈ L, ∃ (j : Fin 2) (l : ℕ), l ≤ i ∧ ‖c‖ = nabs k ϖ ^ ((1 - (b j : ℝ)) / 2 + l)) ∧
      ∀ w, polyAt (jac (blockIndex hi) (pairInd k b hb χ) (blockScalar₂ k N i ϖ)) L w = 0 := by sorry
