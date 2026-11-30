-- Prove2me | Theorems.hex_be.hex_f7.Thm_GlobalTheory_LatticeOnePlaceApprox_exists_int
-- name    : GlobalTheory.LatticeOnePlaceApprox.exists_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:01.528331+00:00
-- url     : https://prove2.me/theorems/bef70689-b8bf-52e5-b35e-44d4f96cbce2
-- title:
--   Lattice One Place Approx: exists int
-- statement:
--   The Lattice One Place Approx construction uses the exists int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationLattice.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationLattice.lean#L10-L32

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LatticeOnePlaceApprox

theorem GlobalTheory.LatticeOnePlaceApprox.exists_int (F : Type) [Field F] [NumberField F] (M : ℕ) (hM : M ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (a : v.adicCompletion F) (ha : a ∈ v.adicCompletionIntegers F) :
    ∃ ρ : 𝓞 F, (∃ w ∈ v.adicCompletionIntegers F, algebraMap F (v.adicCompletion F) (ρ : F) = a + M • w) ∧
      ∀ u : HeightOneSpectrum (𝓞 F), u ≠ v → ∃ w ∈ u.adicCompletionIntegers F,
        algebraMap F (u.adicCompletion F) (ρ : F) = M • w := by sorry
