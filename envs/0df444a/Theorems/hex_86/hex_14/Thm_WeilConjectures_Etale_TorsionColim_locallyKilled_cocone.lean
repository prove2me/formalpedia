-- Prove2me | Theorems.hex_86.hex_14.Thm_WeilConjectures_Etale_TorsionColim_locallyKilled_cocone
-- name    : WeilConjectures.Etale.TorsionColim.locallyKilled_cocone
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:39.838304+00:00
-- url     : https://prove2.me/theorems/8614d45d-13cf-5cec-9964-ff4cb6797910
-- title:
--   Relations of a sheaf are locally killed in its presentation diagram
-- statement:
--   For an abelian sheaf $F$ on $X_{ét}$ (universe $u$), the cocone of its presentation diagram is locally killed: a section of a stage over an affine object that maps to $0$ in $F$ vanishes, locally, at a later stage.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.2 (tag 03SA): on a quasi-compact quasi-separated scheme a torsion abelian sheaf is a filtered colimit of constructible abelian sheaves, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_9e.hex_e9.Def_WeilConjectures_Etale_FilteredColimitSections
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TorsionColim
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {X : Scheme.{u}}
variable (F : SmallEtaleAbelianSheaf X)
variable {F}

theorem WeilConjectures.Etale.TorsionColim.locallyKilled_cocone : LocallyKilled (cocone F) := by sorry
