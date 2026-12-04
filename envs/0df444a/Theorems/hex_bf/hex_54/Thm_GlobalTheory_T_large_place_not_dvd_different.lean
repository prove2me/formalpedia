-- Prove2me | Theorems.hex_bf.hex_54.Thm_GlobalTheory_T_large_place_not_dvd_different
-- name    : GlobalTheory.T.large_place_not_dvd_different
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:20:06.754509+00:00
-- url     : https://prove2.me/theorems/bf54a612-d1ea-5b02-ade7-e4472bbc28a0
-- title:
--   T: large place not dvd different
-- statement:
--   The T construction uses the large place not dvd different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LargePlaceNotDvdDifferentStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LargePlaceNotDvdDifferentStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LargePlaceNotDvdDifferent
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_9f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LargePlaceNotDvdDifferentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.large_place_not_dvd_different : ∀ {D : D7} (large₂ : SizeData₂ D), Rec large₂ → ∀ v : HeightOneSpectrum (𝓞 D.host.F), v ∈ S1 D → ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 D.host.F) := by sorry
