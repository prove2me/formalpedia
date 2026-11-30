-- Prove2me | Theorems.hex_ca.hex_08.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_d_smul_N__b323dea22781
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_d_smul_N__b323dea22781
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:43.03192+00:00
-- url     : https://prove2.me/theorems/ca0861d1-8ef9-42ce-886b-7172a86c1942
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br d smul N  b323dea22781: P2 M Formalism Main Notions Wach Coordinates Br d smul N  b323dea22781
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br d smul N  b323dea22781 construction uses the P2 M Formalism Main Notions Wach Coordinates Br d smul N  b323dea22781 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L151-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L151-L152

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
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
    {I : BaseId W} {T : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_d_smul_N__b323dea22781 (f : PowerSeries O) {x : W.DD T} (hx : x ∈ W.NΔ T) : I.d f • x ∈ W.NΔ T := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«d_smul_NΔ» := P2M_Formalism_MainNotions_WachCoordinates_Br_d_smul_N__b323dea22781
