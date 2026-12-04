-- Prove2me | Theorems.hex_78.hex_e8.Thm_GlobalTheory_SplitCharTrivial_exists_cut
-- name    : GlobalTheory.SplitCharTrivial.exists_cut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:59:49.730281+00:00
-- url     : https://prove2.me/theorems/78e85fae-2d72-576e-bfc6-ba14a3b73ed0
-- title:
--   Split Char Trivial: exists cut
-- statement:
--   The Split Char Trivial construction uses the exists cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialRatAndSplit.lean#L167-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialRatAndSplit.lean#L167-L220

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_0f.hex_39.Thm_GlobalTheory_LevelOpen_exists_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.UnRep GlobalTheory.UnRep.NormOne GlobalTheory.UnRep.SplitRep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitCharTrivial.exists_cut (c : E ≃ₐ[F] E) (hc : ∀ x, c (c x) = x) (N : ℕ) (hN : 0 < N) (α β : 𝓞 E)
    (hβ : 1 + (N : 𝓞 E) * β ≠ 0) (w : E) (hw : w = (1 + N * α) / (1 + N * β)) (hw1 : w * c w = 1) :
    ∃ e : Af F, e * e = e ∧ {v | e v ≠ 0}.Finite ∧ (∀ v, e v ≠ 0 → SplitPl c v) ∧
      ∃ a ∈ intAf F, ∃ b : 𝓞 E, ((1 - e) ⊗ₜ[F] (w - 1) : Af F ⊗[F] E) = N • (a ⊗ₜ[F] (b : E)) := by sorry
