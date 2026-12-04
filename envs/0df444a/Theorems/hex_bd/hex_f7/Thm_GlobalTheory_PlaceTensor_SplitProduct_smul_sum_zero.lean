-- Prove2me | Theorems.hex_bd.hex_f7.Thm_GlobalTheory_PlaceTensor_SplitProduct_smul_sum_zero
-- name    : GlobalTheory.PlaceTensor.SplitProduct.smul_sum_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:43:44.701922+00:00
-- url     : https://prove2.me/theorems/bdf74915-c6db-5068-b7b3-d42531843bf4
-- title:
--   Split Product: smul sum zero
-- statement:
--   The Split Product construction uses the smul sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean#L67-L71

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

theorem GlobalTheory.PlaceTensor.SplitProduct.smul_sum_zero {m n : ℕ} {ι : Type} (s : Finset ι) (b : AE D) (c : ι → AE D) (u : ι → Mx D m n)
    (hu : ∀ j ∈ s, c j • u j = u j) (h : ∀ j ∈ s, b * c j = 0) : b • ∑ j ∈ s, u j = 0 := by sorry
