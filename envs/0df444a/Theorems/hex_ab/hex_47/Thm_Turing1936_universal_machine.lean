-- Prove2me | Theorems.hex_ab.hex_47.Thm_Turing1936_universal_machine
-- name    : Turing1936.universal_machine
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:53.445822+00:00
-- url     : https://prove2.me/theorems/ab47c6eb-0c20-5c3a-87cb-cb1e768bb554
-- title:
--   The universal computing machine (§6) — one machine 𝒰 computes, from the S.D of any M, the same sequence as M
-- statement:
--   There is a single a-machine $\mathcal U$ such that for every machine $M$ (circle-free or circular), $\mathcal U$ started in $q_1$ on the tape of §7 bearing $e$, $e$, then the S.D of $M$ on F-squares and `::`, prints exactly the same (finite or infinite) sequence of figures as $M$ prints from a blank tape.
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - reading: 'a tape on the beginning of which is written the S.D of some computing machine M' (§6) → the §7 layout: e on square 0, e on square 1, the S.D on squares 2, 4, 6, …, :: on the next F-square; reason: §7 (p. 243) states this is the tape 𝒰 starts on
--   - reading: '𝒰 will compute the same sequence as M' → the figure sequences printed agree as finite-or-infinite sequences (each finite prefix of one is a prefix of the other), for every M including circular ones; reason: existence only, as §6 claims; the §7 table itself (known to contain errors) is not asserted
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, The universal computing machine (§6), p. 241-242

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.universal_machine`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- The universal computing machine (§6, pp. 241–242): there is a single a-machine `𝒰` such that,
for every computing machine `M` (circular or not), `𝒰` started on the tape bearing `e`, `e`, the
S.D of `M` on F-squares and `::` (§7, p. 243) prints exactly the same (finite or infinite)
sequence of figures as `M` prints from a blank tape. -/
theorem universal_machine :
    ∃ U : Machine, ∀ M : Machine,
      Machine.SameFigures U (Config.start (inputTape M.sd)) M (Config.start blankTape) := by sorry

end Turing1936
