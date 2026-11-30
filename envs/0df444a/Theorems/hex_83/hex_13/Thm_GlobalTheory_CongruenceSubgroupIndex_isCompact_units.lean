-- Prove2me | Theorems.hex_83.hex_13.Thm_GlobalTheory_CongruenceSubgroupIndex_isCompact_units
-- name    : GlobalTheory.CongruenceSubgroupIndex.isCompact_units
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:38:39.849146+00:00
-- url     : https://prove2.me/theorems/8313b1cd-c908-55fd-8dcf-752b1415171d
-- title:
--   Congruence Subgroup Index: is Compact units
-- statement:
--   The Congruence Subgroup Index construction uses the is Compact units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteIndexZpowersSupCongruence.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteIndexZpowersSupCongruence.lean#L67-L83

import Mathlib
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexZpowersSupCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.CongruenceSubgroupIndex
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GlobalTheory.CongruenceSubgroupIndex.isCompact_units : IsCompact {x : Kˣ | valuation K (x : K) = 1} := by sorry
