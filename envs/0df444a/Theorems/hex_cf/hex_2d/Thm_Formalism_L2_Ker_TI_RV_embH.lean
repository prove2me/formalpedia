-- Prove2me | Theorems.hex_cf.hex_2d.Thm_Formalism_L2_Ker_TI_RV_embH
-- name    : Formalism.L2.Ker.TI.RV_embH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:25:38.950487+00:00
-- url     : https://prove2.me/theorems/cf2dac31-9136-52bd-8273-cead36177439
-- title:
--   TI: RV emb H
-- statement:
--   The TI construction uses the RV emb H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MLConjTranspose.lean#L129-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MLConjTranspose.lean#L129-L135

import Mathlib
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
import Definitions.hex_81.hex_ee.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open Formalism.L2.Th1.H (IsIsom imgLat)
variable {X : Fields} (A : Amb X) {a b : ℕ}

theorem Formalism.L2.Ker.TI.RV_embH (γ : UF X.E a) (γ' : UF X.E b) (y : HomE X.E a b) :
    RV A γ γ' (embH (X.embC A.σ₀) A.δ y) = embH (X.embC A.σ₀) A.δ (γ'.1.toLinearMap ∘ₗ y ∘ₗ γ.1.symm.toLinearMap) := by sorry
