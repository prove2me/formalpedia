-- Prove2me | Theorems.hex_54.hex_db.Thm_Ning2026AFK_weighted_units_zeroSumFree
-- name    : Ning2026AFK.weighted_units_zeroSumFree
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:26:13.473013+00:00
-- url     : https://prove2.me/theorems/54db9020-d3a6-500f-83d8-40ca65c262a0
-- title:
--   Weighted unit sequences are zero-sumfree in $(\mathbb{Z}/k\mathbb{Z})^r$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Unit vectors with arbitrary unit weights.** In $(\mathbb{Z}/k\mathbb{Z})^r$, consider the $r(k-1)$ vectors obtained by taking, for each coordinate $j$ and each of $k-1$ copies, the unit vector $u_j e_j$ where $u_j$ is a unit of $\mathbb{Z}/k\mathbb{Z}$ depending on $j$. The proved theorem `Ning2026AFK.units_zeroSumFree` is the case $u_j=1$ for all $j$.
--
--   This variation allows an arbitrary family of coordinate weights $u : \mathrm{Fin}\ r \to (\mathbb{Z}/k\mathbb{Z})^\times$:
--
--   $$\mathrm{ZeroSumFree}\bigl((j,a)\mapsto u_j e_j\bigr)_{j\in\mathrm{Fin}\ r,\,a\in\mathrm{Fin}\ (k-1)}.$$
--
--   Indeed, in any nonempty sub-sum the $j$-th coordinate is $c_j u_j$ with $1\le c_j\le k-1$ for some $j$ present in the sub-sum, and $c_j u_j=0$ in $\mathbb{Z}/k\mathbb{Z}$ would force $k\mid c_j$ since $u_j$ is a unit — impossible. The statement has been checked by exhaustion for $k\le 6$, $r\le 3$ and all unit weights. A disproof would be one finite zero-sum subsequence for some explicit $(k,r,u)$.
--
--   **Formalization Note.** `ZeroSumFree` is that of `Definitions.Def_Ning2026AFK_Defs`; the sequence is indexed by `Fin r × Fin (k-1)` through `Pi.single`, as in the proved unweighted theorem.
--
--   **Why this is a variation.** Why this is a variation. The unweighted sequence was proved in wave 6 (Dec 2026) and is the standard extremal example for the Davenport constant of $(\mathbb{Z}/k\mathbb{Z})^r$; allowing unit weights is the form in which such blocks are inserted into larger constructions, including the 76-term sequence programme around `Ning2026AFK.seqS`.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Weighted variation of Ning2026AFK.units_zeroSumFree (Proved on Prove2Me, wave 6, Dec 2026; Ning 2026, arXiv:2612.06621), Definitions.Def_Ning2026AFK_Defs. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

/-- Weighted form of `Ning2026AFK.units_zeroSumFree` (Proved): the `r (k-1)` unit
vectors of `(ZMod k)^r`, with the `j`-th coordinate weighted by an arbitrary unit
`u j`, still form a zero-sumfree sequence. -/
theorem weighted_units_zeroSumFree (k r : Nat) (u : Fin r → (ZMod k)ˣ) :
    ZeroSumFree (fun p : Fin r × Fin (k - 1) => (Pi.single p.1 ((u p.1 : ZMod k)) : Fin r → ZMod k)) := by
  sorry

end Ning2026AFK
