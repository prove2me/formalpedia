-- Prove2me | Theorems.hex_56.hex_4b.Thm_Werner2Copy_lemma_2_2
-- name    : Werner2Copy.lemma_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:15.628486+00:00
-- url     : https://prove2.me/theorems/564b9e88-3d48-5c5f-b319-9b8b24967800
-- title:
--   Lemma 2.2 — the flips $F^{(13)},F^{(24)}$ between vectorized matrices give $\mathrm{Tr}(X_1^*Y_2X_2^*Y_1)$ and $\mathrm{Tr}(X_1^*Y_1X_2^*Y_2)$
-- statement:
--   For all $d$ and all $X_1,X_2,Y_1,Y_2\in M_d(\mathbb C)$,
--
--   $$
--   (\langle\mathrm{vec}\,X_1|_{12}\otimes\langle\mathrm{vec}\,X_2|_{34})\,F^{(13)}\,(|\mathrm{vec}\,Y_1\rangle_{12}\otimes|\mathrm{vec}\,Y_2\rangle_{34})=\mathrm{Tr}(X_1^*Y_2X_2^*Y_1),\tag{2}
--   $$
--
--   $$
--   (\langle\mathrm{vec}\,X_1|_{12}\otimes\langle\mathrm{vec}\,X_2|_{34})\,F^{(24)}\,(|\mathrm{vec}\,Y_1\rangle_{12}\otimes|\mathrm{vec}\,Y_2\rangle_{34})=\mathrm{Tr}(X_1^*Y_1X_2^*Y_2).\tag{3}
--   $$
--
--   Differences from the source:
--   - encoding: bra–ket pairing on $(\mathbb C^d)^{\otimes4}$ → `star (tensor (vec X1) (vec X2)) ⬝ᵥ flip13 (tensor (vec Y1) (vec Y2))` on functions of $((i_1,i_2),(i_3,i_4))$; reason: the bra is the entrywise conjugate; same value
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Lemma 2.2, p. 4

import Mathlib
import Definitions.hex_0e.hex_4f.Def_WernerTwoCopy_Vec
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-- **Lemma 2.2**, arXiv:2607.21367v3, p. 4. For all `X1, X2, Y1, Y2 ∈ M_d(C)`,
`(⟨vec X1|_12 ⊗ ⟨vec X2|_34) F^(13) (|vec Y1⟩_12 ⊗ |vec Y2⟩_34) = Tr(X1* Y2 X2* Y1)` (Eq. (2)) and
`(⟨vec X1|_12 ⊗ ⟨vec X2|_34) F^(24) (|vec Y1⟩_12 ⊗ |vec Y2⟩_34) = Tr(X1* Y1 X2* Y2)` (Eq. (3)).
The bra is the entrywise conjugate (`star`), so the pairing is conjugate-linear in the first slot. -/
theorem lemma_2_2 (d : ℕ) (X1 X2 Y1 Y2 : Matrix (Fin d) (Fin d) ℂ) :
    star (tensor (WernerTwoCopy.vec X1) (WernerTwoCopy.vec X2)) ⬝ᵥ flip13 (tensor (WernerTwoCopy.vec Y1) (WernerTwoCopy.vec Y2)) =
        trace (X1ᴴ * Y2 * X2ᴴ * Y1) ∧
      star (tensor (WernerTwoCopy.vec X1) (WernerTwoCopy.vec X2)) ⬝ᵥ flip24 (tensor (WernerTwoCopy.vec Y1) (WernerTwoCopy.vec Y2)) =
        trace (X1ᴴ * Y1 * X2ᴴ * Y2) := by sorry

end Werner2Copy
