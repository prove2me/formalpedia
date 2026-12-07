-- Prove2me | Theorems.hex_91.hex_c3.Thm_GlobalTheory_TwistStepVal_step_val
-- name    : GlobalTheory.TwistStepVal.step_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:59:15.900666+00:00
-- url     : https://prove2.me/theorems/91c304b5-d091-53ed-b3f2-a9f498494f32
-- title:
--   Twist Step Val: step val
-- statement:
--   The Twist Step Val construction uses the step val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepCharacterUniformiserValueUnitAwayTwist.lean#L41-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepCharacterUniformiserValueUnitAwayTwist.lean#L41-L80

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_e6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GSEqZeroOfLt
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulPowIntegral
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_99.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CentralInvolutionRing
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsMulOfCondExp
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterAtUniformizer
import Definitions.hex_57.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubOneMemPow
import Definitions.hex_73.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfUnitOffEmbedding
import Definitions.hex_11.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepCharacterUniformiserValueUnitAwayTwist
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Chars Base stepFac chrW eps idealVal gauss unifAt PsiUnr)
open GlobalTheory GlobalTheory.TwistStepVal

theorem GlobalTheory.TwistStepVal.step_val : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : Consts} (G : GridData Lc sc) (W : G.Weil) (S : GridChoice W Set.univ) {μ₀ : T},
    Lc.Is μ₀ → NumbersIn D.what₂.embLL S μ₀ → ∀ (i j : Fin D.R.m) (t : T) {v : HeightOneSpectrum (𝓞 D.host.F)}
      (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v),
      (Lc.C.mu0 j).UnrAt (GlobalTheory.AdelicU.splitPrime τ) → (G.ch.chiH (D.R.m - i)).UnrAt (GlobalTheory.AdelicU.splitPrime τ) →
      GlobalTheory.AdelicU.splitPrime τ ∈ twPl G t →
      ∃ x : D.what₂.LL, D.what₂.embLL x = ((chrW (GlobalTheory.SqStep.chs G i j t).ν τ (unifAt v) : ℂˣ) : ℂ) ∧
        GlobalTheory.Square.IsAwayUnit (Qn G t) x := by sorry
