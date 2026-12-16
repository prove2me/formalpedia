-- Prove2me | Theorems.hex_7c.hex_53.Thm_PhotonicLXEB_proposition_3
-- name    : PhotonicLXEB.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:38.487485+00:00
-- url     : https://prove2.me/theorems/7c5349ad-80f1-5acc-b36d-29b8148edfa9
-- title:
--   Proposition 3: closed form of $\mathrm{LXE}^{(n)}_{\mathrm{ref}}(|\mathbf n_0\rangle\langle\mathbf n_0|)$ for Boson Sampling
-- statement:
--   For $1\le m$ and $n\le m$,
--   $$\mathrm{LXE}^{(n)}_{\mathrm{ref}}(|\mathbf n_0\rangle\langle\mathbf n_0|)=2^nn!\sum_{r=0}^{\lfloor n/2\rfloor}\frac{2n-4r+1}{2n-2r+1}\,\frac{16^{-r}\binom{2r}r}{\binom{2n-2r}{n-r}(\frac m2)_r(\frac{m+1}2)_{n-r}}.$$
--   (The statement begins on p. 11; the formula (39) is printed on p. 12.)
--
--   Differences from the source:
--   - reading: |n₀⟩ with n photons in m modes → hypothesis n ≤ m; reason: the existence domain of the collision-free input (Eq. (8))
-- source:
--   arXiv:2604.15258v2, Proposition 3, p. 11

import Mathlib
import Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch

namespace PhotonicLXEB

/-- **Proposition 3**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 3, Eq. (39), pp. 11–12. For the collision-free `n`-photon input in `m ≥ n` modes,
`LXE^{(n)}_ref(|n₀⟩⟨n₀|) = 2^n n! Σ_{r=0}^{⌊n/2⌋} (2n − 4r + 1)/(2n − 2r + 1) ·`
`16^{−r} C(2r, r) / (C(2n − 2r, n − r) (m/2)_r ((m+1)/2)_{n−r})`. -/
theorem proposition_3 (m n : ℕ) (hm : 1 ≤ m) (hnm : n ≤ m) :
    lxeRef (n0proj m n) =
      (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
        ∑ r ∈ Finset.range (n / 2 + 1),
          (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
            ((Nat.choose (2 * r) r : ℝ) /
              ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
                poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r))) := by sorry

end PhotonicLXEB
