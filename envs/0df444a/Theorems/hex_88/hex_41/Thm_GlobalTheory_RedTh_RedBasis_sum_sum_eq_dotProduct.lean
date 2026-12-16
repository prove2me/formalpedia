-- Prove2me | Theorems.hex_88.hex_41.Thm_GlobalTheory_RedTh_RedBasis_sum_sum_eq_dotProduct
-- name    : GlobalTheory.RedTh.RedBasis.sum_sum_eq_dotProduct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:50:56.027767+00:00
-- url     : https://prove2.me/theorems/88413603-28f9-5b4c-9626-0edfccd17820
-- title:
--   Red Basis: sum sum eq dot Product
-- statement:
--   The Red Basis construction uses the sum sum eq dot Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSiegelReducedBasisOfPosDefForm.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSiegelReducedBasisOfPosDefForm.lean#L10-L13

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_11.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsHermiteReducedLatticeBasis
import Definitions.hex_99.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSiegelReducedBasisOfPosDefForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped MatrixOrder
open GlobalTheory GlobalTheory.RedTh GlobalTheory.RedTh.RedBasis

theorem GlobalTheory.RedTh.RedBasis.sum_sum_eq_dotProduct {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * G i j = c ⬝ᵥ (G *ᵥ c) := by sorry
