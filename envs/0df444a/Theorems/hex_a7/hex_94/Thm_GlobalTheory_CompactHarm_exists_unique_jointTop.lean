-- Prove2me | Theorems.hex_a7.hex_94.Thm_GlobalTheory_CompactHarm_exists_unique_jointTop
-- name    : GlobalTheory.CompactHarm.exists_unique_jointTop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:35:33.561482+00:00
-- url     : https://prove2.me/theorems/a794d247-113b-57fd-8b3a-f39742ca8113
-- title:
--   Compact Harm: exists unique joint Top
-- statement:
--   The Compact Harm construction uses the exists unique joint Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L216-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L216-L268

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}

theorem GlobalTheory.CompactHarm.exists_unique_jointTop (z : Fin k × Fin m → σ) (hz : Function.Injective z)
    (y : Fin l × Fin m → σ) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
    (hs : ∀ s, (∃ u, z u = s) ∨ ∃ w, y w = s) (h : p + q ≤ m) (hp : p ≤ k) (hq : q ≤ l)
    (a : Fin k → ℕ) (b : Fin l → ℕ) (ha : Antitone a) (hb : Antitone b)
    (ha0 : ∀ c : Fin k, p ≤ c → a c = 0) (hb0 : ∀ d : Fin l, q ≤ d → b d = 0) :
    ∃ P₀ : MvPolynomial σ ℂ, P₀ ≠ 0 ∧
      JointTop z y (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) P₀ ∧
      ∀ P, JointTop z y (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) P →
        ∃ r : ℂ, P = r • P₀ := by sorry
