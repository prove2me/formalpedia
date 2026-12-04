-- Prove2me | Theorems.hex_d5.hex_c3.Thm_GlobalTheory_FockSubBoth_isKMat_inv_zero
-- name    : GlobalTheory.FockSubBoth.isKMat_inv_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:35.490816+00:00
-- url     : https://prove2.me/theorems/d5c30c31-8ef5-554a-8646-7eadfb99fae3
-- title:
--   Fock Sub Both: is KMat inv zero
-- statement:
--   The Fock Sub Both construction uses the is KMat inv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialVectorMaximalCompactMovedBases.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialVectorMaximalCompactMovedBases.lean#L84-L88

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_dc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorMaximalCompactMovedBases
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
open GlobalTheory GlobalTheory.FockSubBoth
open GlobalTheory.FockSubst GlobalTheory.FockCompare GlobalTheory.OrientedHeis Complex

theorem GlobalTheory.FockSubBoth.isKMat_inv_zero {k p : ℕ} {κ : Matrix (Fin k) (Fin k) ℂ} (h : IsKMat p κ) {i j : Fin k}
    (hij : ¬ (i.val < p ↔ j.val < p)) : κ⁻¹ i j = 0 := by sorry
