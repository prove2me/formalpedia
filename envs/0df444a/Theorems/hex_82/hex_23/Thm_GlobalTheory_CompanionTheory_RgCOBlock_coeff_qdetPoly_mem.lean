-- Prove2me | Theorems.hex_82.hex_23.Thm_GlobalTheory_CompanionTheory_RgCOBlock_coeff_qdetPoly_mem
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.coeff_qdetPoly_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:49.014975+00:00
-- url     : https://prove2.me/theorems/8223ca25-3849-58c8-a7b3-e669b7adc766
-- title:
--   Rg COBlock: coeff qdet Poly mem
-- statement:
--   The Rg COBlock construction uses the coeff qdet Poly mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/QuantumDeterminantCoefficientsExpansion.lean#L49-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/QuantumDeterminantCoefficientsExpansion.lean#L49-L73

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_ef.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansion
import Theorems.hex_09.hex_58.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_coeff_qdetPoly_top
import Theorems.hex_78.hex_96.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_evU_apply
import Theorems.hex_79.hex_1b.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_evU_qdetPoly
import Theorems.hex_fc.hex_ab.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_natDegree_qdetPoly_le
import Theorems.hex_bf.hex_34.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_prod_linear
import Theorems.hex_a9.hex_53.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_sum_fin_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GroundTheory.BlockD.FourierDecayAlt.GaugeExists (qdetPoly tmPoly evU evU_apply evU_qdetPoly natDegree_qdetPoly_le
  coeff_qdetPoly_top prod_linear sum_fin_cast)
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.RgCOBlock.coeff_qdetPoly_mem {n : ℕ} (E : Fin n → Fin n → A) (S : Subalgebra ℂ A)
    (hS : ∀ p q, E p q ∈ S) (j : ℕ) : (qdetPoly E).coeff j ∈ S := by sorry
