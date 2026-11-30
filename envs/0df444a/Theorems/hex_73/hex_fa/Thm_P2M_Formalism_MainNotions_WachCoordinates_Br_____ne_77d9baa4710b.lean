-- Prove2me | Theorems.hex_73.hex_fa.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_____ne_77d9baa4710b
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_____ne_77d9baa4710b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:25:28.253823+00:00
-- url     : https://prove2.me/theorems/73fa806a-2dfd-5bc4-868a-0eaa613c606b
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br     ne 77d9baa4710b: P2 M Formalism Main Notions Wach Coordinates Br     ne 77d9baa4710b
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br     ne 77d9baa4710b construction uses the P2 M Formalism Main Notions Wach Coordinates Br     ne 77d9baa4710b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingConditionOfDeltaInvariants.lean#L251-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingConditionOfDeltaInvariants.lean#L251-L254

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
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
variable [IsDomain O]

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_____ne_77d9baa4710b (hR : Ring9 W) : W.π₀₁ ≠ 0 := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«π₀₁_ne» := P2M_Formalism_MainNotions_WachCoordinates_Br_____ne_77d9baa4710b
