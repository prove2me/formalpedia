-- Prove2me | Theorems.hex_96.hex_b4.Thm_GlobalTheory_CompanionTheory_KerPull_Kernel_exists_finite_kernel
-- name    : GlobalTheory.CompanionTheory.KerPull.Kernel.exists_finite_kernel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:13:26.293418+00:00
-- url     : https://prove2.me/theorems/96b42c60-d30f-5e2f-b37d-2a3a0215c84c
-- title:
--   Kernel: exists finite kernel
-- statement:
--   The Kernel construction uses the exists finite kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteGroupHomKernelPullback.lean#L87-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteGroupHomKernelPullback.lean#L87-L103

import Definitions.hex_73.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TrzCob
import Definitions.hex_f0.hex_4c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteGroupHomKernelPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus GlobalTheory.CompanionTheory.KerPull
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerPull GlobalTheory.CompanionTheory.KerPull.Kernel

theorem GlobalTheory.CompanionTheory.KerPull.Kernel.exists_finite_kernel : ∀ (k : Type) [Field k] (A A' : Over (Sp k)) [GrpObj A] [GrpObj A'], IsAbelianScheme A → ∀ (q : A ⟶ A'), IsMonHom q → IsFinite q.left →
    ∃ (H : Over (Sp k)) (_ : GrpObj H) (_ : IsCommMonObj H) (i : H ⟶ A), IsMonHom i ∧ IsFinite H.hom ∧
      IsPullback i (toUnit _) q η[A'] := by sorry
