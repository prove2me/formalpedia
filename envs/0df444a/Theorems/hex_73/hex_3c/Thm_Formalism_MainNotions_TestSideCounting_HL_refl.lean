-- Prove2me | Theorems.hex_73.hex_3c.Thm_Formalism_MainNotions_TestSideCounting_HL_refl
-- name    : Formalism.MainNotions.TestSideCounting.HL_refl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:39.353903+00:00
-- url     : https://prove2.me/theorems/733c9987-7f31-5fe8-a35e-a52a865c72cb
-- title:
--   Test Side Counting: HL refl
-- statement:
--   The Test Side Counting construction uses the HL refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RhoAtGOfPair.lean#L41-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RhoAtGOfPair.lean#L41-L70

import Definitions.hex_88.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTop
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge
import Definitions.hex_1d.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoAtGOfPair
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.HL_refl {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (h : HidaSetting p n' W Qq O Kf ι σ j w) {m : ℕ}
    (X : Fin n' → Fin (m + 1) → ℤ) (hd : IsDominant X) (L : Submodule W (Fin (m + 1) → Qq)) (hL : IsLattice W L)
    (y : Vsp Kf X) (hy : ∀ T ∈ dualLat O Kf (HL (O := O) ι σ X L), T y ∈ Set.range (algebraMap O Kf)) :
    y ∈ HL (O := O) ι σ X L := by sorry
