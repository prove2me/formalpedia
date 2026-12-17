-- Prove2me | Theorems.hex_65.hex_57.Thm_GlobalTheory_GrassTop_rootDiscr_isHomogeneous_sum
-- name    : GlobalTheory.GrassTop.rootDiscr_isHomogeneous_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:43:15.658694+00:00
-- url     : https://prove2.me/theorems/65574577-5b63-5dd1-88a7-787e60db3a56
-- title:
--   Grass Top: root Discr is Homogeneous sum
-- statement:
--   The Grass Top construction uses the root Discr is Homogeneous sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernIsHomogeneousCmType.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernIsHomogeneousCmType.lean#L8-L19

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_9c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernIsHomogeneousCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassTop

theorem GlobalTheory.GrassTop.rootDiscr_isHomogeneous_sum {ι : Type} [Fintype ι] (m : ι → ℕ) :
    (rootDiscr m).IsHomogeneous (∑ τ, m τ * (m τ - 1) / 2) := by sorry
