-- Prove2me | Theorems.hex_84.hex_36.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ParabolicLeviDecomposition_ParabLevi_sub_one_mem_lieN
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi.sub_one_mem_lieN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:21.532579+00:00
-- url     : https://prove2.me/theorems/843629c4-3182-5986-b4d1-3ed480fa54e8
-- title:
--   Parab Levi: sub one mem lie N
-- statement:
--   The Parab Levi construction uses the sub one mem lie N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParabolicLeviDecomposition.lean#L58-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParabolicLeviDecomposition.lean#L58-L72

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.SmGL GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
open GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi
variable {k : Type} [Field k] {r : ℕ} (P : ParabLevi k r)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.ParabLevi.sub_one_mem_lieN {u : GL (Fin r) k} (hu : u ∈ P.N) : u.1 - 1 ∈ P.lieN := by sorry
