-- Prove2me | Theorems.hex_af.hex_10.Thm_GlobalTheory_Mem_Col2_LevTwist_stepZeroHermitianLevel_with_formsFunctional
-- name    : GlobalTheory.Mem.Col2.LevTwist.stepZeroHermitianLevel_with_formsFunctional
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:44:01.707237+00:00
-- url     : https://prove2.me/theorems/af100d88-4cf9-5331-ad63-171b20d11dd6
-- title:
--   Lev Twist: step Zero Hermitian Level with forms Functional
-- statement:
--   The Lev Twist construction uses the step Zero Hermitian Level with forms Functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroHermitianLevelUniformiserKillsValues.lean#L123-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroHermitianLevelUniformiserKillsValues.lean#L123-L162

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_0a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroHermitianLevelUniformiserKillsValues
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevTwist
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.Mem.Col2.LevTwist.stepZeroHermitianLevel_with_formsFunctional (D : D7) (u : D.what₂.Word) {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
    (F : FormsTiedSym D u Ch chOf)
    (L : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
    (hS : SameCar (rank_eq_first_level D.R) L.Lb (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.Lb L.Uloc
      (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.Uloc L.U (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.U
      (fun c => (L.y c).1) (fun c => ((F.cls 0 (Nat.zero_le _) (Or.inl rfl)).y c).1)
      (fun c s => (L.stabI c s).1) (fun c s => ((F.cls 0 (Nat.zero_le _) (Or.inl rfl)).stabI c s).1)) :
    ∃ L' : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u),
      L'.Lb = L.Lb ∧ L'.Uloc = L.Uloc ∧ L'.U = L.U ∧ L'.y = L.y ∧ L'.stabI = L.stabI ∧ L'.splitG = L.splitG ∧ L'.frG = L.frG ∧
      ∀ (w : HeightOneSpectrum (𝓞 D.host.F)) (h : (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ w.asIdeal)
        (a : intV D.host.E w),
        (a : TensorProduct D.host.F D.host.E (w.adicCompletion D.host.F)) =
          inclE (F := D.host.F) (w.adicCompletion D.host.F) ((F.atT.piU : 𝓞 D.host.E) : D.host.E) →
        ∀ m : L'.fM w h, a • m = 0 := by sorry
