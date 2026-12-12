-- Prove2me | Theorems.hex_ce.hex_53.Thm_GlobalTheory_Fam_ChiZero_stepZeroChartLevel_mem_columnLevel_of_stdBase
-- name    : GlobalTheory.Fam.ChiZero.stepZeroChartLevel_mem_columnLevel_of_stdBase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:17:32.896907+00:00
-- url     : https://prove2.me/theorems/ce533e1c-d122-5657-af52-9f4214ee3198
-- title:
--   Chi Zero: step Zero Chart Level mem column Level of std Base
-- statement:
--   The Chi Zero construction uses the step Zero Chart Level mem column Level of std Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StepZeroChartCharacterEqMemberChartCharacterStdB.lean#L86-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StepZeroChartCharacterEqMemberChartCharacterStdB.lean#L86-L114

import Mathlib
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartsReadingStepZero
import Definitions.hex_89.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElementSameCharacterNearBad
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_25.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfMem
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepZeroChartCharacterEqMemberChartCharacterStdB
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.ChiZero
open GlobalTheory.Mem.Col2.MemChart
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 1000000

theorem GlobalTheory.Fam.ChiZero.stepZeroChartLevel_mem_columnLevel_of_stdBase (hI : I.Ok) (hPr : (B.primes X).Ok) (u : B.Word) (a : I.ι) {Ch : Type} {chOf : (I.stp u a 0).Cl → Ch}
    {Lb : Ch → Submodule (𝓞 B.host.E) (Fin (B.R.N 0) → B.host.E)} {U : Ch → Subgroup (GA B (B.R.N 0))} {chi : ∀ β, U β →* ℂˣ}
    {y : (I.stp u a 0).Cl → GA B (B.R.N 0)} {st : ∀ c, (I.stp u a 0).Stab c → GL (Fin (B.R.N 0)) B.host.E}
    {k : Ch → GA B (B.R.N 0)} (hR : I.Reads u a 0 chOf Lb U chi y st k) (c : (I.stp u a 0).Cl)
    (k2 : ∀ w ∈ (B.primes X).vGs, bc (prV (E := B.host.E) (w.under (𝓞 B.host.F))) (k (chOf c)) = 1)
    (x : U (chOf c)) (q : ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u 0) (hq : PtOf (y c * x.1 * k (chOf c)) q) :
    ∃ hx : x.1 ∈ levelZeroSubgroupOfWord I u, chi (chOf c) x = typ0 I u ⟨x.1, hx⟩ := by sorry
