-- Prove2me | Theorems.hex_87.hex_af.Thm_DirectedMap_DihomotopicRel_equivalence
-- name    : DirectedMap.DihomotopicRel.equivalence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:56.10253+00:00
-- url     : https://prove2.me/theorems/87af88f9-999e-552c-95b6-0cf381131cbf
-- title:
--   Dihomotopic Rel: equivalence
-- statement:
--   The Dihomotopic Rel construction uses the equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L691-L691
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L691-L691

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
set_option autoImplicit true
noncomputable section
open DirectedMap
open DirectedMap DirectedUnitInterval
open unitIAux
open scoped unitInterval
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [DirectedSpace X] [DirectedSpace Y] [DirectedSpace Z]
open DirectedMap.DihomotopicRel
variable {S : Set X}

theorem DirectedMap.DihomotopicRel.equivalence : Equivalence (fun f g : D(X, Y) => DihomotopicRel S f g) := by sorry
