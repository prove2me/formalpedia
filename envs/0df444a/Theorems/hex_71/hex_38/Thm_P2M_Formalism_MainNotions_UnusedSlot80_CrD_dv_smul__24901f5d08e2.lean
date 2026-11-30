-- Prove2me | Theorems.hex_71.hex_38.Thm_P2M_Formalism_MainNotions_UnusedSlot80_CrD_dv_smul__24901f5d08e2
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_CrD_dv_smul__24901f5d08e2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:51:43.701137+00:00
-- url     : https://prove2.me/theorems/71381afb-0295-5ce8-ad4c-3d3204f8768e
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Cr D dv smul  24901f5d08e2: P2 M Formalism Main Notions Unused Slot80 Cr D dv smul  24901f5d08e2
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Cr D dv smul  24901f5d08e2 construction uses the P2 M Formalism Main Notions Unused Slot80 Cr D dv smul  24901f5d08e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoeffAlgMul.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoeffAlgMul.lean#L27-L29

import Definitions.hex_83.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineFiltrationAntitone
import Definitions.hex_ae.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoeffAlgMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_CrD_dv_smul__24901f5d08e2 (T : LocLat G Qp LL O) (e : ℕ) {d : ℕ} (b : Fin d → W.DD T) (r : LL) (c : Fin d → LL) :
    dv W T e b (r • c) = r • dv W T e b c := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«CrD».«dv_smul'» := P2M_Formalism_MainNotions_UnusedSlot80_CrD_dv_smul__24901f5d08e2
