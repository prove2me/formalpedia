-- Prove2me | Theorems.hex_d4.hex_a2.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_MapLoc__V_inj_9c729165d40a
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_MapLoc__V_inj_9c729165d40a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:06:13.561747+00:00
-- url     : https://prove2.me/theorems/d4a25dac-54b9-530a-9aa6-235a5119a295
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf Pf Map Loc  V inj 9c729165d40a: P2 M Formalism Main Notions N Ln03 Pf Pf Map Loc  V inj 9c729165d40a
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf Pf Map Loc  V inj 9c729165d40a construction uses the P2 M Formalism Main Notions N Ln03 Pf Pf Map Loc  V inj 9c729165d40a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLoc.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLoc.lean#L19-L29

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_e5.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapLoc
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_MapLoc__V_inj_9c729165d40a (T : LocLat G Qp LL O) : Function.Injective (ιV PD (LL := LL) (V := T.V)) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«Pf_MapLoc_ιV_inj» := P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_MapLoc__V_inj_9c729165d40a
