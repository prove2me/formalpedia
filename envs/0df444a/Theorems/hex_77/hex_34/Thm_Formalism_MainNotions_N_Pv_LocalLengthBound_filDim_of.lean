-- Prove2me | Theorems.hex_77.hex_34.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_filDim_of
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.filDim_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:15:14.500866+00:00
-- url     : https://prove2.me/theorems/77341bed-fe7b-5e2a-b2ba-018358ccb4aa
-- title:
--   Local Length Bound: fil Dim of
-- statement:
--   The Local Length Bound construction uses the fil Dim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/FilDimOf.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/FilDimOf.lean#L18-L28

import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.filDim_of [NeZero n] (W : LocWach PD LL O v n) (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) :
    Formalism.MainNotions.RamifiedCoefficientChains.Sh.FilDim W := by sorry
