-- Prove2me | Theorems.hex_a0.hex_a3.Thm_Ning2026AFK_seqS_first55_zeroSumFree
-- name    : Ning2026AFK.seqS_first55_zeroSumFree
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:38.699168+00:00
-- url     : https://prove2.me/theorems/a0a314e6-68c7-5486-b00b-f7c32f466af0
-- title:
--   The first 55 terms of Ning's 76-term sequence $S$ are zero-sumfree
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **A first block of $S$.** Ning (2026), Section 4, exhibits a 76-term sequence $S$ in $(\mathbb{Z}/6\mathbb{Z})^{15}$ that is zero-sumfree, exceeding the rank bound $15\cdot 5=75$ and refuting the corresponding AFK expectation. Its first 55 terms are the three blocks $W_1W_2W_3$ with their $F$-tails:
--   $W_i = z_i f_i^3\prod_j e_{ij}^2(e_{ij}+f_i)^3$ for $i=1,2,3$, followed by $F_1^4 F_2^4$,
--   before the correcting $u$-terms are appended.
--
--   This variation asserts that this initial segment is already zero-sumfree:
--
--   $$\mathrm{ZeroSumFree}\bigl(S|_{\mathrm{Fin}\ 55}\bigr)\quad\text{in }(\mathbb{Z}/6\mathbb{Z})^{15}.$$
--
--   If the full sequence $S$ is zero-sumfree, every restriction is too, so the statement follows from `Ning2026AFK.seqS_zeroSumFree` once that is proved — or it can be proved directly for the initial segment. Either way it isolates the $W$-blocks, where the zero-sum analysis is purely local to the three groups of coordinates. A disproof would be an explicit nonempty subfamily of the first 55 terms summing to zero, a finite certificate checkable over $(\mathbb{Z}/6\mathbb{Z})^{15}$.
--
--   **Formalization Note.** `seqS` and `ZeroSumFree` are those of `Definitions.Def_Ning2026AFK_Defs`; restriction is along `Fin.castLE`.
--
--   **Why this is a variation.** Why this is a variation. The full 76-term sequence was posed in the December 2026 Ning wave; this variation plays the same problem at its first nontrivial size — the $W$-blocks alone — so that the hard core can be attacked before the correcting terms are understood.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Restriction variation of Ning2026AFK.seqS_zeroSumFree (Open), Ning 2026 Section 4, arXiv:2612.06621, Definitions.Def_Ning2026AFK_Defs. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

/-- The first 55 terms of the 76-term sequence `S` of Ning (2026), Section 4,
form a zero-sumfree sequence: the three blocks `W₁ W₂ W₃` with their `F`-tails,
before the correcting `u`-terms. -/
theorem seqS_first55_zeroSumFree :
    ZeroSumFree (fun i : Fin 55 => seqS (Fin.castLE (show 55 ≤ 76 by norm_num) i)) := by sorry

end Ning2026AFK
