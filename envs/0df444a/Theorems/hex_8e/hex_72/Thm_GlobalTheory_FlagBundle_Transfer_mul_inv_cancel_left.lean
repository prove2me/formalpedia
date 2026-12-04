-- Prove2me | Theorems.hex_8e.hex_72.Thm_GlobalTheory_FlagBundle_Transfer_mul_inv_cancel_left
-- name    : GlobalTheory.FlagBundle.Transfer.mul_inv_cancel_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:36.343327+00:00
-- url     : https://prove2.me/theorems/8e72d845-fe50-5f6c-821a-c97d28fb9072
-- title:
--   Transfer: mul inv cancel left
-- statement:
--   The Transfer construction uses the mul inv cancel left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointCarriesFrameFlagsTransferBetweenFlagBundles.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointCarriesFrameFlagsTransferBetweenFlagBundles.lean#L19-L21

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.Transfer
variable {ι : Type} {m : ι → ℕ}

theorem GlobalTheory.FlagBundle.Transfer.mul_inv_cancel_left {K : Type} [Field K] {g : Mat m K} (hg : ∀ τ, (g τ).det ≠ 0) (X : Mat m K) :
    g * (g⁻¹ * X) = X := by sorry
