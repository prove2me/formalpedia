-- Prove2me | Theorems.hex_d0.hex_17.Thm_GlobalTheory_TwU_AtTrue_goodCharts_mid
-- name    : GlobalTheory.TwU.AtTrue.goodCharts_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:26.50933+00:00
-- url     : https://prove2.me/theorems/d017d427-a020-58d2-a782-b6dc9c54f7e5
-- title:
--   At True: good Charts mid
-- statement:
--   The At True construction uses the good Charts mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnsGoodChartsMiddleSteps.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnsGoodChartsMiddleSteps.lean#L14-L21

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_42.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartsRebasedOneOffLevelPrimeKilledStatement
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainMiddleStageChartsJoinedMemberStatement
import Definitions.hex_3c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnsGoodChartsMiddleSteps
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.AtTrue
set_option maxHeartbeats 4000000

theorem GlobalTheory.TwU.AtTrue.goodCharts_mid : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) {Ch0 : ℕ → Type} {chOf0 : ∀ i, ((I.rec7 l Z).mem u).C.cls i → Ch0 i} (F : FormsTiedSym (I.rec7 l Z) u Ch0 chOf0) (a : I.ι) (Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))), (∀ v, v ∈ Q ↔ I.UnderQ a v) → I.StdF l Z u F → ∀ (i : ℕ) (hi : i ≤ B.R.m), 1 ≤ i → i < B.R.m → ∃ (Ch : Type) (_ : Finite Ch) (chOf : (I.stp u a i).Cl → Ch) (Kc : Fam I l Z u a i hi (badQ (I.rec7 l Z) Q) chOf), ReadsOne I l Z u a i hi chOf Kc ∧ ∀ β, FunKilled (Kc β).lev (X.piT u) ∧ ∃ n : ℕ, 0 < n ∧ ∀ κ, (Kc β).lev.chi κ ^ n = 1 := by sorry
