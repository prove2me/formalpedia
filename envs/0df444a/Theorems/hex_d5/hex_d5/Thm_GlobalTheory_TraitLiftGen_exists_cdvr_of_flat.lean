-- Prove2me | Theorems.hex_d5.hex_d5.Thm_GlobalTheory_TraitLiftGen_exists_cdvr_of_flat
-- name    : GlobalTheory.TraitLiftGen.exists_cdvr_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:55:49.052151+00:00
-- url     : https://prove2.me/theorems/d5d517e0-7c8e-56e2-a307-3e7317b29897
-- title:
--   Trait Lift Gen: exists cdvr of flat
-- statement:
--   The Trait Lift Gen construction uses the exists cdvr of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrLiftEtaleStalk.lean#L65-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrLiftEtaleStalk.lean#L65-L93

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormal
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionReducedOfJacobson
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrLiftEtaleStalk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.TraitLiftGen

theorem GlobalTheory.TraitLiftGen.exists_cdvr_of_flat {A R W : Type} [CommRing A] [CommRing R] [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [CharZero W] [Algebra A R] [Algebra A W] [Module.Flat A R]
    [IsReduced (ResidueField W ⊗[A] R)] [Nontrivial (ResidueField W ⊗[A] R)] {ϖ : W} (hϖ : Irreducible ϖ) :
    ∃ (W' : Type) (_ : CommRing W') (_ : IsDomain W') (_ : IsLocalRing W') (ι : W →+* W') (g : R →+* W'),
      GlobalTheory.UU.CDVR W' ∧ Irreducible (ι ϖ) ∧ ∀ a, g (algebraMap A R a) = ι (algebraMap A W a) := by sorry
