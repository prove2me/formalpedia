-- Prove2me | Theorems.hex_c7.hex_cc.Thm_GlobalTheory_LeviHC_MultiCentre_centre_of_commuting_families_sup
-- name    : GlobalTheory.LeviHC.MultiCentre.centre_of_commuting_families_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:19.018188+00:00
-- url     : https://prove2.me/theorems/c7ccc40a-0943-5381-8cd6-4c21d7b9c196
-- title:
--   Multi Centre: centre of commuting families sup
-- statement:
--   The Multi Centre construction uses the centre of commuting families sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreGeneratedByGelfand.lean#L26-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreGeneratedByGelfand.lean#L26-L58

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_f0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreGeneratedByGelfand
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.MultiCentre
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem GlobalTheory.LeviHC.MultiCentre.centre_of_commuting_families_sup (hRC : RelativeCentre) {ι : Type} (X : ι → Fin n → Fin n → A)
    (hX : ∀ i, Formalism.REAL.GlRel (X i)) (hc : ∀ i j, i ≠ j → ∀ a b c d, X i a b * X j c d = X j c d * X i a b)
    (s : Finset ι) : ∀ C : Subalgebra ℂ A, (∀ i ∈ s, C ≤ Subalgebra.centralizer ℂ (genSet (X i))) →
      ∀ z ∈ s.sup (fun i => Algebra.adjoin ℂ (genSet (X i))) ⊔ C,
        (∀ i ∈ s, z ∈ Subalgebra.centralizer ℂ (genSet (X i))) →
        z ∈ s.sup (fun i => Algebra.adjoin ℂ (Set.range (GlobalTheory.SmoothForms.gelfA (X i)))) ⊔ C := by sorry
