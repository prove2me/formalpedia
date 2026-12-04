-- Prove2me | Theorems.hex_da.hex_83.Thm_GlobalTheory_CompanionTheory_RgConjQdet_conj_single_apply
-- name    : GlobalTheory.CompanionTheory.RgConjQdet.conj_single_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:39:38.991014+00:00
-- url     : https://prove2.me/theorems/da8327a4-f56c-574a-bced-a44bd5c58b51
-- title:
--   Rg Conj Qdet: conj single apply
-- statement:
--   The Rg Conj Qdet construction uses the conj single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ConjQdet.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ConjQdet.lean#L8-L10

import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_dc.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ConjQdet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgConjQdet
open Finset

theorem GlobalTheory.CompanionTheory.RgConjQdet.conj_single_apply {n : ℕ} (U Ui : Matrix (Fin n) (Fin n) ℂ) (p q a b : Fin n) :
    (U * Matrix.single p q 1 * Ui : Matrix (Fin n) (Fin n) ℂ) a b = U a p * Ui q b := by sorry
