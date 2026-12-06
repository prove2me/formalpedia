-- Prove2me | Theorems.hex_54.hex_5a.Thm_PositivityTheory_SiegelWeilFormula_KFP_OswGen_poly_mem
-- name    : PositivityTheory.SiegelWeilFormula.KFP.OswGen.poly_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:32.626613+00:00
-- url     : https://prove2.me/theorems/545ac455-e823-59fb-9f79-d4d6190a545a
-- title:
--   Osw Gen: poly mem
-- statement:
--   The Osw Gen construction uses the poly mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WeilRepresentationGenerators/MulCoordMem.lean#L89-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WeilRepresentationGenerators/MulCoordMem.lean#L89-L115

import Definitions.hex_3f.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_JnArcFin
import Definitions.hex_e8.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_MulCoordMem
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP PositivityTheory.SiegelWeilFormula.KFP.OswGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem PositivityTheory.SiegelWeilFormula.KFP.OswGen.poly_mem (R : RD d) (Q : MvPolynomial (Iw d) ℂ) {g : Yf d → ℂ} (hg : g ∈ SB (Yf d)) :
    (fun X => MvPolynomial.eval (fun i => ((arc R X i : ℝ) : ℂ)) Q * (Real.exp (-(2 * Real.pi * ‖arc R X‖ ^ 2)) : ℂ) *
      g (fin d X)) ∈ R.fock := by sorry
