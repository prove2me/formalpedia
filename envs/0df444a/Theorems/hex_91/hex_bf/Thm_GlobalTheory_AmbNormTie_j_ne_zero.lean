-- Prove2me | Theorems.hex_91.hex_bf.Thm_GlobalTheory_AmbNormTie_j_ne_zero
-- name    : GlobalTheory.AmbNormTie.j_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:04.156279+00:00
-- url     : https://prove2.me/theorems/91bf2ca9-2e89-5afb-9622-10cb152b330f
-- title:
--   Amb Norm Tie: j ne zero
-- statement:
--   The Amb Norm Tie construction uses the j ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormAtStandardFrameEqNormComplexForm.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormAtStandardFrameEqNormComplexForm.lean#L29-L37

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

theorem GlobalTheory.AmbNormTie.j_ne_zero {σ : K →+* ℂ} {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (j : (Fin n → K) →ₛₗ[σ] W) (hli : LinearIndependent ℂ fun i => j (Pi.single i 1))
    {x : Fin n → K} (hx : x ≠ 0) : j x ≠ 0 := by sorry
