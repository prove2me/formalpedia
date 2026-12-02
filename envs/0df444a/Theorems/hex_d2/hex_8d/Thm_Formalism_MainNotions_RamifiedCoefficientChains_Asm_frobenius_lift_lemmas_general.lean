-- Prove2me | Theorems.hex_d2.hex_8d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Asm_frobenius_lift_lemmas_general
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.Asm.frobenius_lift_lemmas_general
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:50:55.843363+00:00
-- url     : https://prove2.me/theorems/d28d6729-c241-5fef-a9ab-ce1e60d26bb9
-- title:
--   Asm: frobenius lift lemmas general
-- statement:
--   The Asm construction uses the frobenius lift lemmas general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusLiftLemmasOfAdmitted.lean#L67-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusLiftLemmasOfAdmitted.lean#L67-L90

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_38.hex_55.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RhoLiftOf
import Definitions.hex_9b.hex_26.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusSqBoundOfLocal
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Definitions.hex_4b.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSeriesDeltaZero
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_eb.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PtTransRec
import Definitions.hex_74.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSZeroSplit
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Definitions.hex_d5.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowerCongruenceOfAdmitted
import Definitions.hex_53.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteMax
import Definitions.hex_95.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerClauseOfAdmitted
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_ea.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfGammaLemmas
import Definitions.hex_fb.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftRingOfUniformizerClause
import Definitions.hex_00.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QPowSmulFrobeniusMem
import Definitions.hex_93.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemGA0ConvVanish
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_64.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LetterConditionGlobal
import Definitions.hex_39.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerClauseOfAdmittedAlt
import Definitions.hex_74.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusLiftLemmasOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Asm
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O]
    [Algebra Zl Ai] {RW : Type} [CommRing RW] [Algebra O RW] {inclR : (TensorProduct Zl O Ai) →ₐ[O] RW}
    {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : TensorProduct Zl O Ai}
    {E : EtTie W (TensorProduct Zl O Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}

theorem Formalism.MainNotions.RamifiedCoefficientChains.Asm.frobenius_lift_lemmas_general [NeZero n] (h1 : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeFree W) (h3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (Ct : CmpTie W E ιdR p1 tS zS)
    (hLev : Formalism.MainNotions.LiftingTheory.CaseA W → 11 ≤ PD.p → Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W)
    (hPT : Formalism.MainNotions.LiftingTheory.CaseA W → 11 ≤ PD.p → Formalism.MainNotions.N.Pv.LocalLengthBound.PtTrans W)
    (hH2 : Formalism.MainNotions.N.Pv.LocalLengthBound.H2Bound W) (hL41 : Formalism.MainNotions.N.Pv.LocalLengthBound.ContentBoundLevel W) (hDN : LemmaDN W)
    (hDN0 : Formalism.MainNotions.N.Pv.LocalLengthBound.LemmaDN0 W) : WachVectorLiftingBound W := by sorry
