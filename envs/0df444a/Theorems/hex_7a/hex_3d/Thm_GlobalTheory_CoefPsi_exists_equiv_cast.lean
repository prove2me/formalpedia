-- Prove2me | Theorems.hex_7a.hex_3d.Thm_GlobalTheory_CoefPsi_exists_equiv_cast
-- name    : GlobalTheory.CoefPsi.exists_equiv_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:46:54.696631+00:00
-- url     : https://prove2.me/theorems/7a3d8e87-6151-56af-911c-8ae007349981
-- title:
--   Coef Psi: exists equiv cast
-- statement:
--   The Coef Psi construction uses the exists equiv cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFockSSelf.lean#L332-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFockSSelf.lean#L332-L340

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_c9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeadingMinorsWeightVectorEqTensorExtremalVectors
import Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
import Definitions.hex_37.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFockSSelf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped Matrix
open GlobalTheory GlobalTheory.CoefPsi
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CoefPsi.exists_equiv_cast (n n' : ℕ) (h : n = n') (lam : ι → ℕ → ℤ) (lam' : ι → DomWeight n')
    (hl : ∀ τ (i : Fin n'), (lam' τ).w i = lam τ i) :
    ∃ A : weylSub n lam ≃ₗ[ℂ] Module.Dual ℂ (Formalism.L2.DIV.VV ℂ lam'), ∀ (g : UG ι n) (F : weylSub n lam),
      A (weylRep n lam g F) =
        A F ∘ₗ Formalism.L2.DIV.rhoK lam'
          (invTrK (fun τ => GlobalTheory.Branching.unitaryIncl n' (GlobalTheory.RowReal.castU h (g τ))))⁻¹ := by sorry
