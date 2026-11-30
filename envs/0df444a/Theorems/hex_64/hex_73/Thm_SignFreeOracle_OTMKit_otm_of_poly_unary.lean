-- Prove2me | Theorems.hex_64.hex_73.Thm_SignFreeOracle_OTMKit_otm_of_poly_unary
-- name    : SignFreeOracle.OTMKit.otm_of_poly_unary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:57:11.034852+00:00
-- url     : https://prove2.me/theorems/647331ab-281e-40f5-889c-3ee16821dad3
-- title:
--   Polynomial-time unary stack programs give oracle Turing machines
-- statement:
--   **Unary inputs: polynomial-time stack programs yield oracle Turing machines.**
--
--   Let $f:\mathbb N\to\{0,1\}^*$ be such that the map $1^m\mapsto f(m)$, from unary numbers to bit strings, is computable in polynomial time in the stack-language model of the OAI rational-hitting library (predicate $\mathrm{Poly}$ on functions $\mathrm{Unary}\to\mathrm{BitWord}$). Then there are an oracle Turing machine $M$ and a polynomial $p\in\mathbb N[X]$ such that for every oracle $O$ and every $m\in\mathbb N$,
--
--   $$
--   M^O(1^m)\ \text{has halted after } p(m)\ \text{steps with output } f(m).
--   $$
--
--   This is the form used for uniformity of circuit families: a family $(C_m)_m$ is uniform when $1^m\mapsto \mathrm{code}(C_m)$ is printed by a polynomial-time machine.
--
--   **Formalization Note** The input $1^m$ is `List.replicate m true`.
-- source:
--   Standard simulation; OAI stack-language Poly framework; used for uniform circuit families in Hamoudi-Le Borgne-Teganahally Sridhara, Sec. 2

import Definitions.hex_21.hex_d2.Def_QAdvFew_PoQOracle_OTM
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004

set_option autoImplicit false

namespace SignFreeOracle.OTMKit

open QAlgorithms.Complexity QAdvFew.PoQOracle OAI.RationalHitting.StackLanguage

theorem otm_of_poly_unary (f : ℕ → Str) (hf : OAI.RationalHitting.StackLanguage.Poly (fun n : Unary => (⟨f n.val⟩ : BitWord))) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ (O : Oracle) (m : ℕ),
      M.result O (List.replicate m true) (p.eval m) ≠ none ∧
      M.output O (List.replicate m true) (p.eval m) = f m := by sorry

end SignFreeOracle.OTMKit
