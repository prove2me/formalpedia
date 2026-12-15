-- Prove2me | Theorems.hex_5a.hex_21.Thm_CatalyticLib_inCL_mono
-- name    : CatalyticLib.inCL_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:43:35.895937+00:00
-- url     : https://prove2.me/theorems/5a219bcd-0403-5627-a325-881e825f2ff8
-- title:
--   Catalytic logspace is monotone in the domain and the relation
-- statement:
--   Let $(D,\mathrm{Rel})$ be a problem in catalytic logspace, in the sense of the platform's catalytic matching development. Let $D'\subseteq D$ and let $\mathrm{Rel}'$ be a relation with $\mathrm{Rel}(x,o)\Rightarrow\mathrm{Rel}'(x,o)$ for every $x\in D'$. Then $(D',\mathrm{Rel}')$ is in catalytic logspace.
--
--   Together with closure under logspace reductions this turns the pulled-back relation $\mathrm{Rel}(f(x),o)$ into the relation of the target problem.
-- source:
--   H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874, Section 2 (definitions of CL and CLP) and the standard closure of logspace classes under logspace many-one reductions (composition by recomputation)

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

/-- Catalytic logspace is monotone: shrinking the domain or enlarging the relation on the
domain keeps a problem in the class. -/
theorem inCL_mono (D D' : List Bool → Prop) (Rel Rel' : List Bool → List Bool → Prop)
    (hD : ∀ x, D' x → D x) (hRel : ∀ x, D' x → ∀ out, Rel x out → Rel' x out)
    (h : CatalyticMatching.General.InCL D Rel) :
    CatalyticMatching.General.InCL D' Rel'
 := by sorry

end CatalyticLib
