-- Prove2me | Theorems.hex_84.hex_b1.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L___cc6cd99a99ed
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L___cc6cd99a99ed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:46:07.050305+00:00
-- url     : https://prove2.me/theorems/84b156bf-11ef-5b6a-9638-ea4adbcc7137
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data L   cc6cd99a99ed: P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data L   cc6cd99a99ed
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data L   cc6cd99a99ed construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data L   cc6cd99a99ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L392-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L392-L394

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L___cc6cd99a99ed {T : LocLat G Qp LL O} {i : ZMod n} {x : W.DD T} (hx : (letE i : LetA O n) • x = x) :
    (letE i : LetA O n) • W.γ T x = W.γ T x := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«truncatedSeriesData».«L_γ» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L___cc6cd99a99ed
