-- Prove2me | Theorems.hex_a8.hex_58.Thm_GlobalTheory_HeckeSplitGen_mem_grpHF_of_good
-- name    : GlobalTheory.HeckeSplitGen.mem_grpHF_of_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:38:33.567486+00:00
-- url     : https://prove2.me/theorems/a858728c-d6ad-5d64-a160-964f44c8623f
-- title:
--   Hecke Split Gen: mem grp HF of good
-- statement:
--   The Hecke Split Gen construction uses the mem grp HF of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSplitCongruenceIdelesOfFinPartEqOne.lean#L149-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSplitCongruenceIdelesOfFinPartEqOne.lean#L149-L189

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSplitGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeSplitGen.mem_grpHF_of_good (σ : E →ₐ[F] E) (N : ℕ) (hN : N ≠ 0) (δ : 𝓞 E)
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    (∀ v ∈ T, ∃ e, IsSplitIdemF σ e ∧ e + cAF σ e = algebraMap (AF F) (AEF F E) (epv v)) →
    ∀ (x : (AEF F E)ˣ) (a b a' b' : AF F), (x : AEF F E) = mkE (F := F) (δ : E) (AF F) a b →
      ((x⁻¹ : (AEF F E)ˣ) : AEF F E) = mkE (F := F) (δ : E) (AF F) a' b' → a.1 = 1 → b.1 = 0 →
      (∀ v ∉ T, ‖a.2 v - 1‖ ≤ ‖(N : v.adicCompletion F)‖ ∧ ‖b.2 v‖ ≤ ‖(N : v.adicCompletion F)‖ ∧
        ‖a'.2 v‖ ≤ 1 ∧ ‖b'.2 v‖ ≤ 1) → x ∈ grpHF σ N := by sorry
