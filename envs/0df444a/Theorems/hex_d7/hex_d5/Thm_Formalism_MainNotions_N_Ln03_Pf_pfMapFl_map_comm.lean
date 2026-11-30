-- Prove2me | Theorems.hex_d7.hex_d5.Thm_Formalism_MainNotions_N_Ln03_Pf_pfMapFl_map_comm
-- name    : Formalism.MainNotions.N.Ln03.Pf.pfMapFl_map_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:17:55.583018+00:00
-- url     : https://prove2.me/theorems/d7d505f1-fea1-5f07-affc-4753c3b8a4f7
-- title:
--   Pf: pf Map Fl map comm
-- statement:
--   The Pf construction uses the pf Map Fl map comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapFl.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapFl.lean#L16-L24

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {LL Qp : Type} [Field LL] [Field Qp] [Algebra Qp LL]
  {V₁ V₂ : Type} [AddCommGroup V₁] [Module LL V₁] [Module Qp V₁] [IsScalarTower Qp LL V₁]
  [AddCommGroup V₂] [Module LL V₂] [Module Qp V₂] [IsScalarTower Qp LL V₂]
  {B₁ B₂ : Type} [AddCommGroup B₁] [Module Qp B₁] [AddCommGroup B₂] [Module Qp B₂]

theorem Formalism.MainNotions.N.Ln03.Pf.pfMapFl_map_comm (f : V₁ →ₗ[LL] V₂) (g : B₁ →ₗ[Qp] B₂) (z : V₁ ⊗[Qp] B₁) :
    AlgebraTensorModule.map f (LinearMap.id : B₂ →ₗ[Qp] B₂)
        (AlgebraTensorModule.map (LinearMap.id : V₁ →ₗ[LL] V₁) g z) =
      AlgebraTensorModule.map (LinearMap.id : V₂ →ₗ[LL] V₂) g
        (AlgebraTensorModule.map f (LinearMap.id : B₁ →ₗ[Qp] B₁) z) := by sorry
