-- Prove2me | Theorems.hex_a7.hex_cc.Thm_SignFreeOracle_OTMKit_otm_of_eval
-- name    : SignFreeOracle.OTMKit.otm_of_eval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:38.668364+00:00
-- url     : https://prove2.me/theorems/a7cc3b00-ba73-567f-83b9-53e98befa23e
-- title:
--   Terminating stack programs compile to oracle Turing machines
-- statement:
--   **Terminating stack programs compile to oracle Turing machines with polynomial overhead.**
--
--   Let $p$ be a program of the OAI stack language over finitely many registers $\{0,\dots,r-1\}$, with designated input register $k_i$ and output register $k_o$, and let $f:\{0,1\}^*\to\{0,1\}^*$. Then there are an oracle Turing machine $M$ and constants $C,k\in\mathbb N$ with the following property. Suppose that, for some oracle $O$, input $x$ and step count $t$, the program $p$ started with $x$ in register $k_i$ (all other registers empty) terminates after $t$ steps with $f(x)$ in register $k_o$ and all other registers empty. Then for every
--
--   $$
--   T\ \ge\ C\,\big(|x|+t+|f(x)|+1\big)^{k},
--   $$
--
--   the machine $M^O(x)$ has halted within $T$ steps and its output tape reads $f(x)$. The machine never queries its oracle.
--
--   The statement transfers computability, and polynomial running time when $t$ is polynomial, from the compositional stack language to the oracle Turing machines in which the platform's complexity classes are defined. No time bound is assumed: it applies to arbitrary terminating programs, e.g. exhaustive searches.
--
--   **Formalization Note** The hypothesis is `Eval p (single ki x) (single ko (f x)) t`; the conclusion is `M.result O x T ≠ none ∧ M.output O x T = f x`.
-- source:
--   Standard simulation: OAI stack-language compiler (Definitions Def_OAIQWRHT000-004, raw_compilation to TM0) followed by a TM0-to-OTM simulation; supports Lemma 3.5 of Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs, Sec. 3.2

import Definitions.hex_21.hex_d2.Def_QAdvFew_PoQOracle_OTM
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004

set_option autoImplicit false

namespace SignFreeOracle.OTMKit

open QAlgorithms.Complexity QAdvFew.PoQOracle OAI.RationalHitting.StackLanguage

theorem otm_of_eval (r : ℕ) (p : OAI.RationalHitting.StackLanguage.Program (Fin r)) (ki ko : Fin r)
    (f : Str → Str) :
    ∃ (M : OTM) (C k : ℕ), ∀ (O : Oracle) (x : Str) (t : ℕ),
      OAI.RationalHitting.StackLanguage.Eval p (OAI.RationalHitting.StackLanguage.single ki x)
        (OAI.RationalHitting.StackLanguage.single ko (f x)) t →
      ∀ T : ℕ, C * (x.length + t + (f x).length + 1) ^ k ≤ T →
        M.result O x T ≠ none ∧ M.output O x T = f x := by sorry

end SignFreeOracle.OTMKit
