-- Prove2me | Theorems.hex_69.hex_96.Thm_Formalism_MainNotions_G_Inhab_finrank_oneG
-- name    : Formalism.MainNotions.G.Inhab.finrank_oneG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:40:58.103673+00:00
-- url     : https://prove2.me/theorems/6996b365-8dd4-5cf7-b127-130f7dcaf105
-- title:
--   Inhab: finrank one G
-- statement:
--   The Inhab construction uses the finrank one G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExampleFunctionModuleEqSpan.lean#L85-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExampleFunctionModuleEqSpan.lean#L85-L97

import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.MainNotions.G.Inhab.finrank_oneG (h : HidaSetting p n' W Qq O Kf ι σ j w) :
    Module.finrank (gat1 h).O (Submodule.span (gat1 h).O {oneG h}) = 1 := by sorry
