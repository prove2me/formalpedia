-- Prove2me | Theorems.hex_7a.hex_78.Thm_GlobalTheory_SS_exists_finite_torusExtension_of_torusExt
-- name    : GlobalTheory.SS.exists_finite_torusExtension_of_torusExt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:07:04.548596+00:00
-- url     : https://prove2.me/theorems/7a78a175-5cb2-4db7-bd5f-00dabe6dd074
-- title:
--   SS: exists finite torus Extension of torus Ext
-- statement:
--   The SS construction uses the exists finite torus Extension of torus Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteSplitTorusExtensionOfTorusExtension.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteSplitTorusExtensionOfTorusExtension.lean#L13-L40

import Mathlib
import Definitions.hex_fd.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_GenericFiberGluing_SemistableCompleteSplit
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_fd.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusIsAffineHomAndSplitsFinite
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_3d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteSplitTorusExtensionOfTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SS

theorem GlobalTheory.SS.exists_finite_torusExtension_of_torusExt : ∀ (k : Type) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G], Nonempty (TorusExt G) → ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : FiniteDimensional k k'), Nonempty (TorusExtension (fieldBaseChange k k' G)) := by sorry
