-- Prove2me | Theorems.hex_b5.hex_24.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_cc____af8b82b2c1ab
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_cc____af8b82b2c1ab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:19.673582+00:00
-- url     : https://prove2.me/theorems/b524a0fd-ecdd-52e0-b553-0ee92427a5cc
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound cc    af8b82b2c1ab: P2 M Formalism Main Notions N Pv Local Length Bound cc    af8b82b2c1ab
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound cc    af8b82b2c1ab construction uses the P2 M Formalism Main Notions N Pv Local Length Bound cc    af8b82b2c1ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/GammaLevelsExpansion.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/GammaLevelsExpansion.lean#L24-L31

import Definitions.hex_e5.hex_04.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExpPowSubOne
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_5b.hex_fe.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_InvConst
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_cc____af8b82b2c1ab (f : PowerSeries O) : constantCoeff (W.φ₀ f) = constantCoeff f := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«cc_φ₀» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_cc____af8b82b2c1ab
