-- Prove2me | Theorems.hex_54.hex_d6.Thm_GlobalTheory_T_charpoly_eq_of_semisimplification
-- name    : GlobalTheory.T.charpoly_eq_of_semisimplification
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:37:43.539881+00:00
-- url     : https://prove2.me/theorems/54d6e0c8-01b0-46cb-af17-dd52e9256f5b
-- title:
--   T: charpoly eq of semisimplification
-- statement:
--   The T construction uses the charpoly eq of semisimplification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyEqOfSemisimplificationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyEqOfSemisimplificationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplificationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.charpoly_eq_of_semisimplification : ∀ {k Γ : Type} [Field k] [Group Γ] {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (s : Representation k Γ W) (ρ : Representation k Γ V), GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsSemisimplificationOf s ρ → ∀ g, LinearMap.charpoly (s g) = LinearMap.charpoly (ρ g) := by sorry
