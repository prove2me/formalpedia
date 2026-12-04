-- Prove2me | Theorems.hex_5c.hex_57.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_inv
-- name    : GlobalTheory.FlagBundle.QuotDual.restBlock_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:21:34.749182+00:00
-- url     : https://prove2.me/theorems/5c57ee55-9abe-54da-b57b-0a2ec0cd0044
-- title:
--   Quot Dual: rest Block inv
-- statement:
--   The Quot Dual construction uses the rest Block inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeDualBasisQuotientFrameBlock.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLatticeDualBasisQuotientFrameBlock.lean#L35-L37

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_99.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.QuotDual
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]

theorem GlobalTheory.FlagBundle.QuotDual.restBlock_inv {O : Subring K} (τ : ι) {g : Mat m K} (hg : Par k O g) :
    (restBlock k τ g)⁻¹ = restBlock k τ g⁻¹ := by sorry
