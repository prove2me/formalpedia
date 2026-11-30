-- Prove2me | Theorems.hex_62.hex_dc.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InN_i_c_c95365956be2
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InN_i_c_c95365956be2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:45:57.057272+00:00
-- url     : https://prove2.me/theorems/62dc9e79-2a1a-5ae1-b122-cb7861ef2f12
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data In N i c c95365956be2: P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data In N i c c95365956be2
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data In N i c c95365956be2 construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data In N i c c95365956be2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L327-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/HermFlagUnipotentAnisotropicVectorSubMem.lean#L327-L329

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

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InN_i_c_c95365956be2 (T : LocLat G Qp LL O) (i : ZMod n) {w : W.DD T} {c : ℕ → W.DD T}
    (hc : Formalism.MainNotions.CrystallineLiftingInputs.IsSer W T i w c) (y : ℕ) : Formalism.MainNotions.LiftingTheory.InNΔi W T i (c y) := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«truncatedSeriesData».«InNΔi_c» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_InN_i_c_c95365956be2
