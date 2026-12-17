-- Prove2me | Theorems.hex_ae.hex_6e.Thm_GlobalTheory_RamStepZero_inner_foldr
-- name    : GlobalTheory.RamStepZero.inner_foldr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:19.788248+00:00
-- url     : https://prove2.me/theorems/ae6e9b70-6e2c-5681-97ac-b25d9834c768
-- title:
--   Ram Step Zero: inner foldr
-- statement:
--   The Ram Step Zero construction uses the inner foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelPrimeOperatorsStepZeroScaleNorms.lean#L184-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelPrimeOperatorsStepZeroScaleNorms.lean#L184-L200

import Mathlib
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_35.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonStepZeroScalarFormsEqPosMulInnerStatement
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsStepZeroScaleNorms
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_66.hex_67.Thm_PI_UnitaryGroupMassFormula_UJClassMass_resChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.SeeSaw ValuativeRel IsLocalRing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RamStepZero
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
  (p : ι → SplitPt D k) {S : HSp D} {n : Type} [Fintype n] [DecidableEq n] (β : ∀ i, Frame (p i) S n) (Q : ι → Pair k n)
  (q : Unif k) (χ' : ι → AddChar 𝓀[k] ℂ) (η : ι → 𝓀[k]ˣ)

theorem GlobalTheory.RamStepZero.inner_foldr (hRU : RamUnitary D) (hS : CoCpt S) (vS : Vol S) (χ : ι → AddChar k Circle)
    (hχ : ∀ i, HasConductor (χ i) 1) (hinj : Function.Injective fun i => (p i).v) :
    ∀ I : List ι, I.Nodup → ∀ f f' : GA D S → ℂ, (∀ i ∈ I, RamAt (β i) (Q i) f) → (∀ i ∈ I, RamAt (β i) (Q i) f') →
      ∫ g in vS.𝓕, I.foldr (fun j h => sOp (β j) (Q j) q (resChar (χ j) (hχ j) q) (η j) h) f g *
          star (I.foldr (fun j h => sOp (β j) (Q j) q (resChar (χ j) (hχ j) q) (η j) h) f' g) ∂vS.μ =
        (resCard k : ℂ) ^ (Fintype.card n * I.length) * ∫ g in vS.𝓕, f g * star (f' g) ∂vS.μ
  := by sorry
