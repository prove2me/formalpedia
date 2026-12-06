-- Prove2me | Theorems.hex_85.hex_02.Thm_PositivityTheory_Rg_BcB_CG_ReproA_haar_restrict_eq
-- name    : PositivityTheory.Rg.BcB.CG.ReproA.haar_restrict_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:01.962761+00:00
-- url     : https://prove2.me/theorems/8502a228-6758-5e3e-97a4-0e6087184650
-- title:
--   Repro A: haar restrict eq
-- statement:
--   The Repro A construction uses the haar restrict eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L149-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L149-L193

import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_c9.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.ReproA

theorem PositivityTheory.Rg.BcB.CG.ReproA.haar_restrict_eq {X A : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X]
    [BorelSpace X] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    (ν : Measure X) [ν.IsHaarMeasure] (lam0 : Measure A) [lam0.IsHaarMeasure] (P : X →* A) (hP : Continuous P)
    (σ : A →* X) (hσ : ∀ a, P (σ a) = a) (U0 : Subgroup X) (hU0 : IsOpen (U0 : Set X)) (hσU : ∀ a, σ a ∈ U0)
    (hprop : ∀ C : Set A, IsCompact C → ∃ D : Set X, IsCompact D ∧ (U0 : Set X) ∩ P ⁻¹' C ⊆ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : A → ℂ, Continuous F → HasCompactSupport F →
      ∫ x, (U0 : Set X).indicator (fun x => F (P x)) x ∂ν = c * ∫ a, F a ∂lam0 := by sorry
