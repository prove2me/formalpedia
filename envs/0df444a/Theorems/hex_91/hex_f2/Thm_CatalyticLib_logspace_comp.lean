-- Prove2me | Theorems.hex_91.hex_f2.Thm_CatalyticLib_logspace_comp
-- name    : CatalyticLib.logspace_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:42:45.045815+00:00
-- url     : https://prove2.me/theorems/91f2b0fa-fd52-55bc-b02d-aa854fd453ba
-- title:
--   Logspace-computable functions are closed under composition
-- statement:
--   If $f$ and $g$ are logspace-computable functions on bit strings, then so is $f\circ g$.
--
--   Logspace computability is the platform's notion: a deterministic transducer with a read-only input, one binary work tape of logarithmic size and a write-only output, running in polynomial time (an empty catalytic tape). The composed transducer runs the one for $f$ and recomputes each symbol of $g(x)$ on demand by rerunning the one for $g$.
-- source:
--   H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874, Section 2; the standard closure of logspace-computable functions under composition (composition by recomputation)

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

theorem logspace_comp (f g : List Bool → List Bool)
    (hf : LogspaceComputable f) (hg : LogspaceComputable g) :
    LogspaceComputable (f ∘ g) := by sorry

end CatalyticLib
