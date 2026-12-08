-- Prove2me | Theorems.hex_53.hex_eb.Thm_GlobalTheory_CapKilled_mem_space
-- name    : GlobalTheory.CapKilled.mem_space
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:47:05.849679+00:00
-- url     : https://prove2.me/theorems/53eb729f-2cca-549c-94f0-b70c7f14786d
-- title:
--   Cap Killed: mem space
-- statement:
--   The Cap Killed construction uses the mem space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKilled.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKilled.lean#L47-L54

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_77.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMaps
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.AutGrowth
open GlobalTheory GlobalTheory.CapKilled
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CapKilled.mem_space {L : Subgroup (GL (Fin a) (Af E))} {W : Submodule ℂ (Kinf E a → ℂ)}
    {q : (E →+* ℂ) → ℂ → Polynomial ℂ} {ψ : Sm E a} :
    ψ ∈ space E a L W q ↔ (∀ γ g, ψ.1 (ratGL E a γ * g) = ψ.1 g) ∧ (∀ k ∈ L, finRep E a k ψ = ψ) ∧
      (∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k ψ).1 g) ∈ W) ∧
      (∀ τ u, Polynomial.aeval (cap τ u) (q τ u) ψ = 0) ∧ ψ ∈ tame E a := by sorry
