-- Prove2me | Theorems.hex_96.hex_c6.Thm_GlobalTheory_RedTh_RedBasis_exists_transpose_mul_self
-- name    : GlobalTheory.RedTh.RedBasis.exists_transpose_mul_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:59:04.021501+00:00
-- url     : https://prove2.me/theorems/96c6b7bb-6941-5df3-8545-c11eb70ebc08
-- title:
--   Red Basis: exists transpose mul self
-- statement:
--   The Red Basis construction uses the exists transpose mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSiegelReducedBasisOfPosDefForm.lean#L15-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSiegelReducedBasisOfPosDefForm.lean#L15-L40

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_11.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsHermiteReducedLatticeBasis
import Definitions.hex_99.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSiegelReducedBasisOfPosDefForm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.RedTh.RedBasis.exists_transpose_mul_self {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hs : Gᵀ = G)
    (hp : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G i j) :
    ∃ g : Matrix (Fin n) (Fin n) ℝ, g.det ≠ 0 ∧ gᵀ * g = G := by sorry
