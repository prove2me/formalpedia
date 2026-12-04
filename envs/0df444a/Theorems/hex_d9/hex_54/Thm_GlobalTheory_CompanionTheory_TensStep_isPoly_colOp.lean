-- Prove2me | Theorems.hex_d9.hex_54.Thm_GlobalTheory_CompanionTheory_TensStep_isPoly_colOp
-- name    : GlobalTheory.CompanionTheory.TensStep.isPoly_colOp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:12:33.744785+00:00
-- url     : https://prove2.me/theorems/d954c02a-a08f-5802-b36c-a9bf7c71defc
-- title:
--   Tens Step: is Poly col Op
-- statement:
--   The Tens Step construction uses the is Poly col Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTensorDecomposition.lean#L192-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTensorDecomposition.lean#L192-L196

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_ca.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_CharacteristicIdentity
import Definitions.hex_33.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensStep
open GlobalTheory.CompanionTheory.Inh.CharId Formalism.REAL CompanionTheory.RgExh
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem GlobalTheory.CompanionTheory.TensStep.isPoly_colOp (M : ℂ → Fin n → Fin n → Module.End ℂ V)
    (h : ∀ a b, IsPolyFun fun u => M u a b) : IsPolyFun fun u => colOp (M u) := by sorry
