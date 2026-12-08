-- Prove2me | Theorems.hex_8b.hex_2b.Thm_PhotonicLXEB_proposition_4
-- name    : PhotonicLXEB.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:37.926487+00:00
-- url     : https://prove2.me/theorems/8b2b13d1-11ac-555e-99a4-52d42035319d
-- title:
--   Proposition 4: closed form of the Scattershot Boson Sampling reference value
-- statement:
--   For $1\le d\le m$ and every $n$,
--   $$\mathrm{LXE}_{\mathrm{ref,SBS}}(m,n,d)=\frac{2^{2n}}{\binom{d+n-1}n^2}\sum_{r=0}^{\lfloor n/2\rfloor}\frac{2n-4r+1}{2n-2r+1}\,\frac{2^{-4r}\binom{2r}r}{\binom{2n-2r}{n-r}}\,\frac{(\frac d2)_{n-r}(\frac{d-1}2)_r}{(\frac m2)_r(\frac{m+1}2)_{n-r}}.$$
--
--   Differences from the source:
--   - reading: heralding pattern m ∈ S_{d,n} injected as the input |m⟩ of the m-mode interferometer → |m⟩ is the m-mode Fock state |m_1,…,m_d,0,…,0⟩, and LXE_ref,SBS is defined by (54); reason: the d sources occupy d of the m input modes; by Haar invariance the choice of modes does not matter
-- source:
--   arXiv:2604.15258v2, Proposition 4, p. 14

import Mathlib
import Definitions.hex_11.hex_69.Def_PhotonicLXEB_sbs
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch

namespace PhotonicLXEB

/-- **Proposition 4**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 4, Eq. (56), p. 14. For Scattershot Boson Sampling with `1 ≤ d ≤ m` sources,
`LXE_ref,SBS(m, n, d) = 2^{2n} / C(d + n − 1, n)² · Σ_{r=0}^{⌊n/2⌋} (2n − 4r + 1)/(2n − 2r + 1) ·`
`2^{−4r} C(2r, r)/C(2n − 2r, n − r) · (d/2)_{n−r} ((d−1)/2)_r / ((m/2)_r ((m+1)/2)_{n−r})`. -/
theorem proposition_4 (m n d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    lxeRefSBS m n d =
      (2 : ℝ) ^ (2 * n) / (Nat.choose (d + n - 1) n : ℝ) ^ 2 *
        ∑ r ∈ Finset.range (n / 2 + 1),
          (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
            ((Nat.choose (2 * r) r : ℝ) /
              ((2 : ℝ) ^ (4 * r) * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ))) *
            (poch ((d : ℝ) / 2) (n - r) * poch (((d : ℝ) - 1) / 2) r /
              (poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r))) := by sorry

end PhotonicLXEB
