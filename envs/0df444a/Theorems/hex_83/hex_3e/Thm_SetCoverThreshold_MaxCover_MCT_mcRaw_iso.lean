-- Prove2me | Theorems.hex_83.hex_3e.Thm_SetCoverThreshold_MaxCover_MCT_mcRaw_iso
-- name    : SetCoverThreshold.MaxCover.MCT.mcRaw_iso
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:57.343918+00:00
-- url     : https://prove2.me/theorems/833e8082-7fe1-5a9c-927d-8a1a446f4227
-- title:
--   The explicit instance has the same size and optimum as maxCoverInst
-- statement:
--   Let $\varphi$ be a 3CNF-5 formula (of the set-cover mission, viewed as a `MaxCover.Formula5` by `ofSC`), let $\mathrm{code}:\{0..k-1\}\times\{0..\ell-1\}\to\{0,1\}$ be the code words of the $k$ provers, and let $\mathrm{tab}$ be a table with $\mathrm{code}(i,j)=\mathrm{tab}[i][j]$. Then the explicit instance $J=$ `mcRaw φ ℓ k tab` and the instance $I=$ `maxCoverInst φ code` of §5 have the same number of points and the same optimum:
--
--   $$n(J)=n(I),\qquad \mathrm{opt}(J)=\mathrm{opt}(I).$$
--
--   Indeed $J$ is obtained from $I$ by an explicit renumbering of the points, a renumbering of the sets, and the addition of empty and repeated sets, none of which changes the largest number of points covered by $kQ$ sets. This transfers the gap of Theorem 5.3 (stated for `maxCoverInst`) to an instance that a polynomial-time machine can write down.
-- source:
--   Feige 1998, A threshold of ln n for approximating set cover, J. ACM 45(4) 634–652, https://doi.org/10.1145/285055.285059, p. 649, proof of Theorem 5.3 (the reduction is polynomial for constant k and ℓ)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit

namespace SetCoverThreshold.MaxCover.MCT

theorem mcRaw_iso (φ : SetCoverThreshold.SetCover.Formula5) (k ℓ : ℕ)
    (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) :
    (mcRaw φ.toCNF ℓ k tab).n = (maxCoverInst (ofSC φ) code).n ∧
      opt (mcRaw φ.toCNF ℓ k tab) = opt (maxCoverInst (ofSC φ) code) := by sorry

end SetCoverThreshold.MaxCover.MCT
