-- Prove2me | Theorems.hex_b4.hex_a3.Thm_GlobalTheory_T_exists_finite_splitTorusExtension_of_torusExtension
-- name    : GlobalTheory.T.exists_finite_splitTorusExtension_of_torusExtension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:27:25.198136+00:00
-- url     : https://prove2.me/theorems/b4a30b43-34e0-42e2-8be6-99e882bd7936
-- title:
--   T: exists finite split Torus Extension of torus Extension
-- statement:
--   The T construction uses the exists finite split Torus Extension of torus Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteSplitTorusExtensionOfTorusExtensionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFiniteSplitTorusExtensionOfTorusExtensionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteSplitTorusExtensionOfTorusExtension
import Definitions.hex_fd.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_GenericFiberGluing_SemistableCompleteSplit
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteSplitTorusExtensionOfTorusExtensionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_splitTorusExtension_of_torusExtension : ∀ (k : Type) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G], Nonempty (TorusExt G) → ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : FiniteDimensional k k'), Nonempty (TorusExtension (fieldBaseChange k k' G)) := by sorry
