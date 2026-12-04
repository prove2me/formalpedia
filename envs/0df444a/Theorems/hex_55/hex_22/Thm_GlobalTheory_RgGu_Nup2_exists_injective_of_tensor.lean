-- Prove2me | Theorems.hex_55.hex_22.Thm_GlobalTheory_RgGu_Nup2_exists_injective_of_tensor
-- name    : GlobalTheory.RgGu.Nup2.exists_injective_of_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:31:01.314621+00:00
-- url     : https://prove2.me/theorems/5522ec05-7085-5dc1-8ef2-a2b5dda5e1ec
-- title:
--   Nup2: exists injective of tensor
-- statement:
--   The Nup2 construction uses the exists injective of tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/NuPairInjectivity/DerivSub.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/NuPairInjectivity/DerivSub.lean#L14-L46

import Mathlib
import Definitions.hex_f8.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivSub
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_67.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_NuPairInjectivity_DerivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZDerivJac
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Nup2

theorem GlobalTheory.RgGu.Nup2.exists_injective_of_tensor {α : Type} [DecidableEq α] {Γ X : α → Type} [∀ a, Group (Γ a)]
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] (ρ : ∀ a, Representation ℂ (Γ a) (X a)) (i : α)
    (hi : (ρ i).IsIrreducible) {D : Type} [AddCommGroup D] [Module ℂ D] (R : Representation ℂ (Γ i) D)
    (φ : PiTensorProduct ℂ X →ₗ[ℂ] D) (hφ : ∀ g x, φ (piTensor ρ (Pi.mulSingle i g) x) = R g (φ x)) (hne : φ ≠ 0) :
    ∃ f : (ρ i).IntertwiningMap R, Function.Injective f := by sorry
