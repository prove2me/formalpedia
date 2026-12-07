-- Prove2me | Theorems.hex_8e.hex_52.Thm_SchaeferGraphRamsey_strongArrowing_in_pi2
-- name    : SchaeferGraphRamsey.strongArrowing_in_pi2
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T22:35:13.174142+00:00
-- url     : https://prove2.me/theorems/8e520439-0dc1-541e-a09e-08a616149535
-- title:
--   Strong Arrowing is in $\Pi_2^p$
-- statement:
--   The language of adjacency-matrix encodings of finite graph triples $(F,G,H)$ for which every symmetric red-blue colouring of $F$ contains either a red copy of $G$ induced in $F$ or a blue copy of $H$ induced in $F$ belongs to $\Pi_2^p$.
-- source:
--   Schaefer, §5, Theorem 5.1 (membership half), https://doi.org/10.1006/jcss.2000.1729

import Mathlib
import Definitions.hex_59.hex_d6.Def_SchaeferGraphRamsey_Core
import Definitions.hex_4a.hex_35.Def_SchaeferGraphRamsey_Pi2P
namespace SchaeferGraphRamsey
theorem strongArrowing_in_pi2 : strongArrowingLanguage ∈ Pi2P GraphSymbol := by sorry
end SchaeferGraphRamsey
