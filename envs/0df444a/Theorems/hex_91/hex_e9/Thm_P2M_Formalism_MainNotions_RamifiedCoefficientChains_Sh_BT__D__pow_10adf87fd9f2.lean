-- Prove2me | Theorems.hex_91.hex_e9.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT__D__pow_10adf87fd9f2
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT__D__pow_10adf87fd9f2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:33:43.104766+00:00
-- url     : https://prove2.me/theorems/91e93438-6e61-5caf-bc01-40790da10d38
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains Sh BT  D  pow 10adf87fd9f2: P2 M Formalism Main Notions Ramified Coefficient Chains Sh BT  D  pow 10adf87fd9f2
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains Sh BT  D  pow 10adf87fd9f2 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains Sh BT  D  pow 10adf87fd9f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvaluationAtUniformizerPower.lean#L272-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvaluationAtUniformizerPower.lean#L272-L276

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT__D__pow_10adf87fd9f2 (T : LocLat G Qp LL O) (g : W.Gam) (j : ℕ) (x : W.DD T) :
    W.γD T g (((W.φD T) ^ j) x) = ((W.φD T) ^ j) (W.γD T g x) := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«Sh».«BT».«γD_φpow» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT__D__pow_10adf87fd9f2
