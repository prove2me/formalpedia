-- Prove2me | Theorems.hex_68.hex_06.Thm_GlobalTheory_T_exists_fg_subalgebra_isSeparated_pullback_snd
-- name    : GlobalTheory.T.exists_fg_subalgebra_isSeparated_pullback_snd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T15:15:25.093473+00:00
-- url     : https://prove2.me/theorems/6806ce5b-a471-42cd-847f-03cad829f1cf
-- title:
--   T: exists fg subalgebra is Separated pullback snd
-- statement:
--   The T construction uses the exists fg subalgebra is Separated pullback snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFgIsSeparatedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFgIsSeparatedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_af.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparatedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj

theorem GlobalTheory.T.exists_fg_subalgebra_isSeparated_pullback_snd : ∀ (k V : Type) [CommRing k] [IsNoetherianRing k] [CommRing V] [Algebra k V] (X : Scheme.{0}) (p : X ⟶ Sp k), LocallyOfFiniteType p → QuasiCompact p → IsSeparated (pullback.snd p (spMap (algebraMap k V))) → ∃ R : Subalgebra k V, R.FG ∧ IsSeparated (pullback.snd p (spMap (algebraMap k R))) := by sorry
