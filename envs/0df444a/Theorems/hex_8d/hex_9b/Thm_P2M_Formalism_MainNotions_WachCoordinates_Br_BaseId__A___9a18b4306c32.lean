-- Prove2me | Theorems.hex_8d.hex_9b.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_BaseId__A___9a18b4306c32
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_BaseId__A___9a18b4306c32
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:57:41.849182+00:00
-- url     : https://prove2.me/theorems/8d9b91dc-f121-4f65-ab81-5d4dd6631e8e
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br Base Id  A   9a18b4306c32: P2 M Formalism Main Notions Wach Coordinates Br Base Id  A   9a18b4306c32
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br Base Id  A   9a18b4306c32 construction uses the P2 M Formalism Main Notions Wach Coordinates Br Base Id  A   9a18b4306c32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CoordHomMapTrace.lean#L84-L88

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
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
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {W}

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_BaseId__A___9a18b4306c32 (I : BaseId W) (δ : W.Gam) (hδ : δ ∈ W.DelF) (a : PowerSeries O) :
    W.γA δ (I.d a) = I.d a := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«BaseId».«γA_Δ» := P2M_Formalism_MainNotions_WachCoordinates_Br_BaseId__A___9a18b4306c32
