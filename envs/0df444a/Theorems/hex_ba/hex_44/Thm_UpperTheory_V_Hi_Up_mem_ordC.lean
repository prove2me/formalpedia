-- Prove2me | Theorems.hex_ba.hex_44.Thm_UpperTheory_V_Hi_Up_mem_ordC
-- name    : UpperTheory.V.Hi.Up.mem_ordC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:28:47.669144+00:00
-- url     : https://prove2.me/theorems/ba442818-73b3-5068-a622-daa5bc8dd453
-- title:
--   Up: mem ord C
-- statement:
--   The Up construction uses the mem ord C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean#L205-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/MemOrdC.lean#L205-L208

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_fc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_MemOrdC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem UpperTheory.V.Hi.Up.mem_ordC {M : Type} [AddCommGroup M] [Module ℂ M] (π : Representation ℂ (GL (Fin n) k) M) (c : ℕ)
    (φ : (glIwa k n).T →* ℂˣ) (μ : ℕ → ℂ) (v : M) :
    v ∈ ordC π c φ μ ↔ v ∈ (glIwa k n).eig π c φ ∧ ∀ j ≤ n, (glIwa k n).uOp π (al k n j) v = μ j • v := by sorry
