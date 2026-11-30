-- Prove2me | Theorems.hex_d6.hex_66.Thm_SPGT_Tools_prism_parity
-- name    : SPGT.Tools.prism_parity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:30.755164+00:00
-- url     : https://prove2.me/theorems/d66671bf-3761-5085-8e4e-92523c4861c2
-- title:
--   In a Berge graph the three paths of a prism have the same parity
-- statement:
--   Let $G$ be Berge and let $P_1,P_2,P_3$ form a prism in $G$. Then all three paths $P_i$ have lengths of the same parity: for all $i,j$, $|P_i|$ is even iff $|P_j|$ is even. (The union of any two of the paths is a hole of length $|P_i|+|P_j|+2$.)
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 119 (definition of even and odd prisms)

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.Tools

theorem prism_parity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (P : Fin 3 → List V)
    (hP : IsPrism G P) (i j : Fin 3) : Even ((P i).length - 1) ↔ Even ((P j).length - 1) := by sorry

end SPGT.Tools
