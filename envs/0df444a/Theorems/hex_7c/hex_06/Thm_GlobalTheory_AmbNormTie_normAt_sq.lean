-- Prove2me | Theorems.hex_7c.hex_06.Thm_GlobalTheory_AmbNormTie_normAt_sq
-- name    : GlobalTheory.AmbNormTie.normAt_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:28:44.37719+00:00
-- url     : https://prove2.me/theorems/7c06172c-4748-5696-9c54-10b963489e07
-- title:
--   Amb Norm Tie: norm At sq
-- statement:
--   The Amb Norm Tie construction uses the norm At sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormAtStandardFrameEqNormComplexForm.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormAtStandardFrameEqNormComplexForm.lean#L39-L45

import Mathlib
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefMapEmbeddingOfPositiveAtPlaceStatement
import Definitions.hex_1b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TargetMtOfAmbTie
import Definitions.hex_51.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormAtStandardFrameEqNormComplexForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.DIV Formalism.L2.Rows GlobalTheory.AmbCrd
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.AmbNormTie
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.AmbNormTie.normAt_sq {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K V) (Xf : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K) (x : V) :
    Formalism.HermitianLatticesTheory.normAt b Xf v x ^ 2 = (Formalism.HermitianLatticesTheory.majAt b Xf v x x).re := by sorry
