-- Prove2me | Theorems.hex_60.hex_b9.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__Di_eq_21f580253bd3
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__Di_eq_21f580253bd3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:33.125137+00:00
-- url     : https://prove2.me/theorems/60b926b5-13d2-5f53-81cf-0610cb2064fd
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound rk  Di eq 21f580253bd3: P2 M Formalism Main Notions N Pv Local Length Bound rk  Di eq 21f580253bd3
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound rk  Di eq 21f580253bd3 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound rk  Di eq 21f580253bd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkFilLevEq.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkFilLevEq.lean#L34-L40

import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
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
variable [NeZero n] (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__Di_eq_21f580253bd3 (hK : Function.Bijective (algebraMap K₀ K)) (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n) (τ : K →ₐ[Qp] LL)
    (hτ : τ.comp (IsScalarTower.toAlgHom Qp K₀ K) = W.emb i) :
    Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i = DdRE PD T.ρ τ := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«rk_ιDi_eq» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__Di_eq_21f580253bd3
