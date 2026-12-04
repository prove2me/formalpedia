-- Prove2me | Theorems.hex_b3.hex_32.Thm_GlobalTheory_PlaceTensor_SplitProduct_isFam_update
-- name    : GlobalTheory.PlaceTensor.SplitProduct.isFam_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:54:21.215486+00:00
-- url     : https://prove2.me/theorems/b332d083-246b-5fd8-a80b-042869318997
-- title:
--   Split Product: is Fam update
-- statement:
--   The Split Product construction uses the is Fam update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean#L113-L125

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.SplitProduct
variable {D : D7}

theorem GlobalTheory.PlaceTensor.SplitProduct.isFam_update {S T : HSp D} {ι : Type} [DecidableEq ι] [DecidableEq (Place D)] {s : Finset ι} {v : ι → FinPl D}
    (hv : Set.InjOn v s) {f₀ : WO S T → ℂ} {Tm : ι → (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)} {Φ : ι → WO S T → ℂ}
    {x : Place D → WO S T → ℂ} {j : ι} (hj : j ∈ s) {G : WO S T → ℂ}
    (hx : IsFam s v f₀ Tm (Function.update Φ j G) x) (G' : WO S T → ℂ) :
    IsFam s v f₀ Tm (Function.update Φ j G') (Function.update x (.inl (v j)) (Tm j G')) := by sorry
