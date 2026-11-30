-- Prove2me | Theorems.hex_5d.hex_d7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen_p_ne_zero_O__8835f3f4d59c
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UGen_p_ne_zero_O__8835f3f4d59c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:55:03.754733+00:00
-- url     : https://prove2.me/theorems/5dd76965-8785-48be-9cf8-06be89534438
-- title:
--   P2 M Formalism Main Notions Unused Slot80 UGen p ne zero O  8835f3f4d59c: P2 M Formalism Main Notions Unused Slot80 UGen p ne zero O  8835f3f4d59c
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 UGen p ne zero O  8835f3f4d59c construction uses the P2 M Formalism Main Notions Unused Slot80 UGen p ne zero O  8835f3f4d59c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipAevalUniformizer.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipAevalUniformizer.lean#L87-L92

import Definitions.hex_84.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_InId0OfMem
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_ef.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipAevalUniformizer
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
local notation "aev" => Polynomial.aeval (AlgHom.toLinearMap (W.γE W.gam) : Module.End O W.EE)
variable [IsDomain O]
include W

theorem P2M_Formalism_MainNotions_UnusedSlot80_UGen_p_ne_zero_O__8835f3f4d59c : ((PD.p : ℕ) : O) ≠ 0 := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UGen».«p_ne_zero_O'» := P2M_Formalism_MainNotions_UnusedSlot80_UGen_p_ne_zero_O__8835f3f4d59c
