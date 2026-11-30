-- Prove2me | Theorems.hex_68.hex_5e.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_mapLocL_map__VB_pow_c6843c2720d9
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_mapLocL_map__VB_pow_c6843c2720d9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:37.337464+00:00
-- url     : https://prove2.me/theorems/685eafdc-7099-53d4-ab46-ace835686679
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf map Loc L map  VB pow c6843c2720d9: P2 M Formalism Main Notions N Ln03 Pf map Loc L map  VB pow c6843c2720d9
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf map Loc L map  VB pow c6843c2720d9 construction uses the P2 M Formalism Main Notions N Ln03 Pf map Loc L map  VB pow c6843c2720d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLocL.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLocL.lean#L105-L112

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_ba.hex_44.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapLocL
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_mapLocL_map__VB_pow_c6843c2720d9 {T₁ T₂ : LocLat G Qp LL O} (f : T₁.V →ₗ[LL] T₂.V) (e : ℕ)
    (z : T₁.V ⊗[Qp] B) :
    AlgebraTensorModule.map f (LinearMap.id : B →ₗ[Qp] B) (((φVB PD (LL := LL) (V := T₁.V)) ^ e) z) =
      ((φVB PD (LL := LL) (V := T₂.V)) ^ e) (AlgebraTensorModule.map f (LinearMap.id : B →ₗ[Qp] B) z) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«mapLocL_map_φVB_pow» := P2M_Formalism_MainNotions_N_Ln03_Pf_mapLocL_map__VB_pow_c6843c2720d9
