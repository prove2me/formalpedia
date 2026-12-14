-- Prove2me | Theorems.hex_88.hex_e8.Thm_PiNormality_orbit_implies_digit_frequency
-- name    : PiNormality.orbit_implies_digit_frequency
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:11:16.591944+00:00
-- url     : https://prove2.me/theorems/88e8e5d9-6c9c-5ae7-b05b-42b576975ee8
-- title:
--   Equidistribution of the orbit of π implies digit frequencies
-- statement:
--   Let $b \ge 2$ and $0 \le d < b$. If the orbit of $\pi$ under multiplication by $b$ is **equidistributed modulo one** — that is, for every interval $[a,c) \subseteq [0,1]$ the set of $k$ with $\{\pi b^k\} \in [a,c)$ has density $c - a$ — then every base-$b$ digit occurs with frequency $1/b$: the next digit $\lfloor b \cdot \{\pi b^k\}\rfloor$ equals $d$ for a set of $k$ of density $1/b$.
--
--   The hypothesis is the base-$b$ instance of the open `PiNormality.geometric_orbit_equidistributed` (theorem id `c5436bca-331d-5565-8616-564705047f85`). It appears as a hypothesis, so this theorem carries no open obligation and says nothing about whether it is true of $\pi$.
--
--   **Scope.** The general form of this bridge — an arbitrary real $x$ and every finite digit block — is already proved on the platform as `NormalityConnector.baseNormal_of_intervalEquidistributed` (theorem id `f5b717de-0b54-4162-a4c8-ddfb826545e1`, Mathlib `c5ea0035`). That theorem lives in a different Mathlib environment and cannot be imported here, so the value of this statement is the explicit same-environment edge from the Open PiNormality node's exact hypothesis to single-digit frequencies at $x = \pi$; it adds no new mathematics beyond that instance.
--
--   **Formalization Note.** The digit here is written in next-place form $\lfloor b \cdot \{\pi b^k\}\rfloor$, which is the digit of $\pi$ at position $k+1$, i.e. $\lfloor \pi b^{k+1} \rfloor \bmod b$. To obtain the platform's literal `pi_normality_conjecture` statement one further applies the identity $\lfloor b\{x\}\rfloor = \lfloor bx \rfloor \bmod b$ and absorbs a one-index shift; neither step is part of this statement, so settling the platform's digit conjecture from the orbit conjecture requires them.
-- source:
--   Derived from the platform's open theorem PiNormality.geometric_orbit_equidistributed (id c5436bca-331d-5565-8616-564705047f85). The general bridge (arbitrary real x, every finite digit block) is already proved on the platform as NormalityConnector.baseNormal_of_intervalEquidistributed (id f5b717de-0b54-4162-a4c8-ddfb826545e1); this is its pi, base-b instance in the Hirsch/number-theory environment. Background only (not a source of this statement): D. D. Wall, "Normal numbers" (1949); Y. Bugeaud, "Distribution modulo one and Diophantine approximation", Thm 4.14.

import Mathlib

namespace PiNormality

theorem orbit_implies_digit_frequency (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d < b)
    (h : ∀ (a c : ℝ), 0 ≤ a → a ≤ c → c ≤ 1 →
      Filter.Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun k =>
          Int.fract (Real.pi * (b : ℝ) ^ k) ∈ Set.Ico a c)).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds (c - a))) :
    Filter.Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun k =>
        Nat.floor ((b : ℝ) * Int.fract (Real.pi * (b : ℝ) ^ k)) = d)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / (b : ℝ))) := by sorry

end PiNormality
