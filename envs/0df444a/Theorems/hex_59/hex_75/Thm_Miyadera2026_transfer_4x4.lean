-- Prove2me | Theorems.hex_59.hex_75.Thm_Miyadera2026_transfer_4x4
-- name    : Miyadera2026.transfer_4x4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:33:55.683655+00:00
-- url     : https://prove2.me/theorems/5975307b-8855-5452-8bbf-f917f1d3771c
-- title:
--   Lemma 7.2: the 4 x 4 transfer matrix
-- statement:
--   For $z\ne0$: $G_i(z)=a(z)^{\mathsf T}T(z)^{i}E\,T(z)^{n-1-i}\mathbf 1$, and $\det(xI-T(z))=x^4-x^2-(z+z^{-1})x-1$. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Lemma 7.2

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem transfer_4x4 (n : ℕ) (i : Fin n) (z : ℂ) (hz : z ≠ 0) :
    G n i z = vecA z ⬝ᵥ ((matT z ^ i.val * matE * matT z ^ (n - 1 - i.val)) *ᵥ fun _ => 1) ∧
    ∀ x : ℂ, (x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - matT z).det =
      x ^ 4 - x ^ 2 - (z + z⁻¹) * x - 1 := by sorry

end Miyadera2026
