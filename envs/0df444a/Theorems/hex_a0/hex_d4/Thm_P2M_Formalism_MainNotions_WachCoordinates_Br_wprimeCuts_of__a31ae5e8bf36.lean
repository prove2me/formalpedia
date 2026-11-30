-- Prove2me | Theorems.hex_a0.hex_d4.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_wprimeCuts_of__a31ae5e8bf36
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_wprimeCuts_of__a31ae5e8bf36
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:09:13.718235+00:00
-- url     : https://prove2.me/theorems/a0d457ed-6d89-432d-965b-8485fe656fa8
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br wprime Cuts of  a31ae5e8bf36: P2 M Formalism Main Notions Wach Coordinates Br wprime Cuts of  a31ae5e8bf36
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br wprime Cuts of  a31ae5e8bf36 construction uses the P2 M Formalism Main Notions Wach Coordinates Br wprime Cuts of  a31ae5e8bf36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankEqOneOfBijective.lean#L226-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankEqOneOfBijective.lean#L226-L235

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_wprimeCuts_of__a31ae5e8bf36 {Cc : ℝ} (hK : Function.Bijective (algebraMap K₀ K)) (hs : W.s = 1)
    (hp : PD.p ≠ 2) (hR : Formalism.MainNotions.LiftingTheory.coreWR W Cc) (hS : Formalism.MainNotions.LiftingTheory.coreWX W)
    {F : LatHom T₁.L T₂.L} {C₁ : Coord W I T₁} {C₂ : Coord W I T₂} (h : CoordHom C₁ C₂ F)
    (hΔ : IsUnit ((W.DelF.card : ℕ) : O)) (hc₁ : CrysLat PD T₁) (hc₂ : CrysLat PD T₂) (hon : F.Onto)
    (Mb₁ hb₁ H₂ : ZMod n → ℕ)
    (hJ : ∀ i, JumpsAtE PD T₁ W.emb i (Set.Icc (-(Mb₁ i : ℤ)) (hb₁ i)))
    {j : ℕ} {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (hC : CutsOK n j ty cuts arcLen) :
    Formalism.ExponentWindows.E.WPrimeCuts (latHomOf h) (cutsOf hC) (rrPar PD.p n (Mb₁ + hb₁) H₂ cuts) := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«wprimeCuts_of'» := P2M_Formalism_MainNotions_WachCoordinates_Br_wprimeCuts_of__a31ae5e8bf36
