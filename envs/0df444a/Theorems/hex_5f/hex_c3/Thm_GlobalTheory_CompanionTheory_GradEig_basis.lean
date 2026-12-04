-- Prove2me | Theorems.hex_5f.hex_c3.Thm_GlobalTheory_CompanionTheory_GradEig_basis
-- name    : GlobalTheory.CompanionTheory.GradEig.basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:13:58.555858+00:00
-- url     : https://prove2.me/theorems/5fc30484-3c47-5466-a285-efa9d5fc092d
-- title:
--   Grad Eig: basis
-- statement:
--   The Grad Eig construction uses the basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetBasis.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetBasis.lean#L160-L162

import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_a0.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL GlobalTheory.SmGL

theorem GlobalTheory.CompanionTheory.GradEig.basis : CompanionTheory.RgExh.Dec.J.Basis := by sorry
