-- Prove2me | Theorems.hex_c2.hex_ee.Thm_Formalism_L2_Ker_TI_conjH_symm_apply
-- name    : Formalism.L2.Ker.TI.conjH_symm_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:33.004078+00:00
-- url     : https://prove2.me/theorems/c2ee0e7c-30d5-5f25-a785-59b512ee786a
-- title:
--   TI: conj H symm apply
-- statement:
--   The TI construction uses the conj H symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/ConjHSymmApply.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/ConjHSymmApply.lean#L22-L23

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_75.hex_9d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_ConjHSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] {a b : ℕ}

theorem Formalism.L2.Ker.TI.conjH_symm_apply (γ : Sp E a ≃ₗ[E] Sp E a) (γ' : Sp E b ≃ₗ[E] Sp E b) (y : HomE E a b) :
    (conjH γ γ').symm y = γ'.symm.toLinearMap ∘ₗ y ∘ₗ γ.toLinearMap := by sorry
