-- Prove2me | Theorems.hex_5e.hex_51.Thm_OpenProblems_QEDE018_WindowCount_monoOn_card
-- name    : OpenProblems.QEDE018.WindowCount.monoOn_card
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:30:01.316489+00:00
-- url     : https://prove2.me/theorems/5e51abd1-7ec3-5a60-906a-497938ccc4da
-- title:
--   Number of colourings constant on the blocks of a partition
-- statement:
--   Let $T=(T_1,\dots,T_n)$ be Wang tiles over $[c]$ with edge colours $N,E,S,W$ (the setting of QED-E018), and let $\varphi:[m]\hookrightarrow[n]$ be injective. $T$ is *monochromatic on $Q$ through $\varphi$* (`monoOn`) if any two slots $(s,d),(s',d')$ in a common block of $Q$ carry the same colour: $d(T_{\varphi(s)})=d'(T_{\varphi(s')})$.
--
--   Let $Q$ be a partition of the $4m$ slots of $[m]$. The number of tuples $T\in([c]^4)^n$ that are monochromatic on $Q$ through $\varphi$ is exactly
--   $$c^{\,4(n-m)+|Q|}.$$
--
--   Thus such a pattern has probability $c^{-(4m-|Q|)}$ under uniform colours.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
theorem monoOn_card {c n m : ℕ} (φ : Fin m ↪ Fin n) (Q : Blocks m)
    (hQ : part Q) :
    Nat.card {T : Tuple c n // monoOn T φ Q} =
      c ^ (4 * (n - m) + Q.card) := by sorry
end OpenProblems.QEDE018.WindowCount
