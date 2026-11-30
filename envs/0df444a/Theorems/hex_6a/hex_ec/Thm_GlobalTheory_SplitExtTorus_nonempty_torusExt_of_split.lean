-- Prove2me | Theorems.hex_6a.hex_ec.Thm_GlobalTheory_SplitExtTorus_nonempty_torusExt_of_split
-- name    : GlobalTheory.SplitExtTorus.nonempty_torusExt_of_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:02:25.285454+00:00
-- url     : https://prove2.me/theorems/6aec51da-b91d-400a-bab1-720de031277a
-- title:
--   Split Ext Torus: nonempty torus Ext of split
-- statement:
--   The Split Ext Torus construction uses the nonempty torus Ext of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyTorusExtOfSplit.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyTorusExtOfSplit.lean#L43-L44

import Mathlib
import Definitions.hex_fd.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_GenericFiberGluing_SemistableCompleteSplit
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_86.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTorusExtOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SplitExtTorus

theorem GlobalTheory.SplitExtTorus.nonempty_torusExt_of_split : ∀ (k : Type) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G], Nonempty (TorusExtension G) → Nonempty (TorusExt G) := by sorry
