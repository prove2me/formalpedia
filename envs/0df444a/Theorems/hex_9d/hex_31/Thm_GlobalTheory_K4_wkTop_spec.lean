-- Prove2me | Theorems.hex_9d.hex_31.Thm_GlobalTheory_K4_wkTop_spec
-- name    : GlobalTheory.K4.wkTop_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:47:19.245178+00:00
-- url     : https://prove2.me/theorems/9d3112f3-f1a2-543b-9b4b-ad72f88bb405
-- title:
--   K4: wk Top spec
-- statement:
--   The K4 construction uses the wk Top spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToK.lean#L181-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToK.lean#L181-L197

import Mathlib
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_03.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassEqKummerCharacterOfChosenRootFunctionFi
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfJKMem
import Definitions.hex_7e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapConstEqOfIsAlgClosed
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLevStatement
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCupProductCoboundaryTheoremStatement
import Definitions.hex_92.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToK
import Theorems.hex_8a.hex_ec.Thm_GlobalTheory_K4_wkTop_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ
attribute [local instance] algMdl

theorem GlobalTheory.K4.wkTop_spec : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε)
    (l n r N : ℕ) (x : ZMod N) (c d : ℕ), l.Prime → 0 < N → 1 ≤ r + n → Nat.Coprime l N → 1 < c → 1 < d →
    Nat.Coprime c (6 * l * N) → Nat.Coprime d (6 * l * N) →
    (∃ η, IsTopEta X (l ^ (r + n) * N) (topChar X (l ^ (r + n) * N) l n (topU X l (r + n) N x c))
      (topChar X (l ^ (r + n) * N) l n (topV X l (r + n) N d)) η) ∧
    ∀ σ ∈ fixMu Ω (l ^ (r + n) * N),
      IsTopW (K := topL X (l ^ (r + n) * N)) (topZeta X (l ^ (r + n) * N) l n)
        (topChar X (l ^ (r + n) * N) l n (topU X l (r + n) N x c))
        (topChar X (l ^ (r + n) * N) l n (topV X l (r + n) N d))
        (topEta X (l ^ (r + n) * N) (topChar X (l ^ (r + n) * N) l n (topU X l (r + n) N x c))
          (topChar X (l ^ (r + n) * N) l n (topV X l (r + n) N d)))
        (topLift X (l ^ (r + n) * N) σ)⁻¹ ⟨wkTop X l n r N x c d σ, wkTop_mem X l n r N x c d σ⟩ := by sorry
