-- Prove2me | Theorems.hex_7f.hex_90.Thm_GlobalTheory_siegel_unipotent_inv_bounded
-- name    : GlobalTheory.siegel_unipotent_inv_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:12:09.617895+00:00
-- url     : https://prove2.me/theorems/7f9024cd-ccde-5eed-97ad-f437e74bc635
-- title:
--   Global Theory: siegel unipotent inv bounded
-- statement:
--   The Global Theory construction uses the siegel unipotent inv bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelUnipotentInverseEntriesBounded.lean#L6-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelUnipotentInverseEntriesBounded.lean#L6-L37

import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_22.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelUnipotentInverseEntriesBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.siegel_unipotent_inv_bounded : ∀ n : ℕ, ∃ c : ℝ, ∀ u : Matrix (Fin n) (Fin n) ℝ, (∀ i, u i i = 1) → (∀ i j, j < i → u i j = 0) → (∀ i j, i < j → |u i j| ≤ 1 / 2) → ∃ v : Matrix (Fin n) (Fin n) ℝ, v * u = 1 ∧ u * v = 1 ∧ (∀ i j, j < i → v i j = 0) ∧ ∀ i j, |v i j| ≤ c := by sorry
