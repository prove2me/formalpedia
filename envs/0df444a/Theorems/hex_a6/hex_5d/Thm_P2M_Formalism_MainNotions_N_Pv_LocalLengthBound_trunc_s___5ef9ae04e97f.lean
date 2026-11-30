-- Prove2me | Theorems.hex_a6.hex_5d.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_trunc_s___5ef9ae04e97f
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_trunc_s___5ef9ae04e97f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:40:51.282101+00:00
-- url     : https://prove2.me/theorems/a65d153d-4063-43fe-aee5-6f9413cccb1b
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound trunc s   5ef9ae04e97f: P2 M Formalism Main Notions N Pv Local Length Bound trunc s   5ef9ae04e97f
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound trunc s   5ef9ae04e97f construction uses the P2 M Formalism Main Notions N Pv Local Length Bound trunc s   5ef9ae04e97f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSeriesDeltaZero.lean#L38-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSeriesDeltaZero.lean#L38-L98

import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SemisimpleLetterIffForallMem
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_4b.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSeriesDeltaZero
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
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_trunc_s___5ef9ae04e97f [IsDomain O] {j M X σ y : ℕ} {r s : LetA O n} (hr : Formalism.MainNotions.CrystallineLiftingInputs.IsRem W j M X y r)
    (hrs : ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * s = ((PD.p : ℕ) : LetA O n) ^ σ * r)
    (δ : W.Gam) (hδ : δ ∈ W.DelF) : W.γA δ s = s := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«trunc_s_Δ» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_trunc_s___5ef9ae04e97f
