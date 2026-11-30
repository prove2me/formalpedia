-- Prove2me | Theorems.hex_d0.hex_48.Thm_BookProof_CarlemanGeneralHop_sum_ltG
-- name    : BookProof.CarlemanGeneralHop.sum_ltG
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T22:42:36.173695+00:00
-- url     : https://prove2.me/theorems/d048ed42-6f4c-4e2f-95b4-89b08e824bb5
-- title:
--   `BookProof.CarlemanGeneralHop.sum_ltG` {w : ℂ} {c c' : (Fin d →₀ ℕ) → ℝ} {p m : Fin d →₀ ℕ} (hcomp : ∀ b : Fin d →₀ ℕ, (∀ k, m k ≤ b k) → c' (hshift p m b) = c b)...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCarlemanGeneralHop`.
--
--   `BookProof.CarlemanGeneralHop.sum_ltG` {w : ℂ} {c c' : (Fin d →₀ ℕ) → ℝ} {p m : Fin d →₀ ℕ} (hcomp : ∀ b : Fin d →₀ ℕ, (∀ k, m k ≤ b k) → c' (hshift p m b) = c b) (hvanL : ∀ a : Fin d →₀ ℕ, ¬ (∀ k, p k ≤ a k) → c' a = 0) (A : Finset (Fin d →₀ ℕ)) : ∑ a ∈ A, ltG u w c' p m a = (starRingEnd ℂ) (∑ b ∈ hopB A p m, rtG u w c p m b)
--
--   Formalization note: Lean 4 identifier `BookProof.CarlemanGeneralHop.sum_ltG`.

-- Generated from ChapterCarlemanGeneralHop.lean — theorem BookProof.CarlemanGeneralHop.sum_ltG
import Definitions.hex_81.hex_6a.Def_ChapterHermiteCarlemanEsaPromoted
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Mathlib
import Definitions.hex_43.hex_eb.Def_ChapterCarlemanGeneralHopPromoted
import Definitions.hex_43.hex_eb.Def_ChapterCarlemanGeneralHopPromoted
open BookProof.CarlemanGeneralHop



open Finset
open BookProof.HermiteCarleman
open BookProof.CarlemanTwoStep

noncomputable section

variable {d : ℕ}

variable {u : (Fin d →₀ ℕ) → ℂ}

theorem BookProof.CarlemanGeneralHop.sum_ltG {w : ℂ} {c c' : (Fin d →₀ ℕ) → ℝ} {p m : Fin d →₀ ℕ}
    (hcomp : ∀ b : Fin d →₀ ℕ, (∀ k, m k ≤ b k) → c' (hshift p m b) = c b)
    (hvanL : ∀ a : Fin d →₀ ℕ, ¬ (∀ k, p k ≤ a k) → c' a = 0) (A : Finset (Fin d →₀ ℕ)) :
    ∑ a ∈ A, ltG u w c' p m a
      = (starRingEnd ℂ) (∑ b ∈ hopB A p m, rtG u w c p m b) := by sorry
