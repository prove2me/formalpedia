-- Prove2me | Theorems.hex_6d.hex_0a.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_idempotent_mul_self__404fe7572a07
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_idempotent_mul_self__404fe7572a07
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:08.893292+00:00
-- url     : https://prove2.me/theorems/6d0aa8cb-6fb3-48c3-a87c-e4078e7d9c69
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 idempotent mul self  404fe7572a07: P2 M Formalism Main Notions Ramified Coefficient Chains S9 idempotent mul self  404fe7572a07
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 idempotent mul self  404fe7572a07 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 idempotent mul self  404fe7572a07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInvariantPreimageAverage.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInvariantPreimageAverage.lean#L68-L71

import Definitions.hex_83.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaGsOfLemGAB
import Definitions.hex_1a.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsMemMapEqSmul
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumSubEqSumIocOfSub
import Definitions.hex_64.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LetterConditionGlobal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_6e.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInvariantPreimageAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_idempotent_mul_self__404fe7572a07 (i : ZMod n) : (letE i : LetA O n) * letE i = letE i := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«idempotent_mul_self'» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_idempotent_mul_self__404fe7572a07
