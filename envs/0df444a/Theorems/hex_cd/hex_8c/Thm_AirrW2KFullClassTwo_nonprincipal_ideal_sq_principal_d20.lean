-- Prove2me | Theorems.hex_cd.hex_8c.Thm_AirrW2KFullClassTwo_nonprincipal_ideal_sq_principal_d20
-- name    : AirrW2KFullClassTwo.nonprincipal_ideal_sq_principal_d20
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:36.516026+00:00
-- url     : https://prove2.me/theorems/cd8cae37-3aab-5271-b40e-1d2eb503b5da
-- title:
--   Non-Principal Ideal $Q = (2, 1+\sqrt{-5})$ with $Q^2 = (2)$ in $\mathbb{Z}[\sqrt{-5}]$
-- statement:
--   Warm-up: prove $Q$ is not principal while $Q^2 = (2)$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-1ZFQER60GQ96RTAW`](https://airr.science/papers/ARR-2026-1ZFQER60GQ96RTAW/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1ZFQER60GQ96RTAW, https://airr.science/papers/ARR-2026-1ZFQER60GQ96RTAW/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_99.hex_44.Def_AirrW2KFullClassTwo

open AirrW2KFullClassTwo

theorem AirrW2KFullClassTwo.nonprincipal_ideal_sq_principal_d20 :
    let Q := IdealGen2 (c1 := 0) (c0 := -5) ⟨2, 0⟩ ⟨1, 1⟩
    (¬ ∃ g : QuadInt 0 (-5), ∀ x, Q x ↔ IdealGen1 g x) ∧
    (∀ x : QuadInt 0 (-5), InIdealPow Q 2 x ↔ IdealGen1 ⟨2, 0⟩ x) := by sorry
