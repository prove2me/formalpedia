-- Prove2me | Theorems.hex_92.hex_9a.Thm_GlobalTheory_GLp_OneLabel_eq_zero_of_mem_ker
-- name    : GlobalTheory.GLp.OneLabel.eq_zero_of_mem_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:04:21.53794+00:00
-- url     : https://prove2.me/theorems/929a6963-1c50-5465-912c-a6f3735f8ac2
-- title:
--   One Label: eq zero of mem ker
-- statement:
--   The One Label construction uses the eq zero of mem ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelUniqueOfIrreducible.lean#L74-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelUniqueOfIrreducible.lean#L74-L110

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_f6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariantStatement
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CartanDecomposition
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.OneLabel
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {K Γ U U' : Type} [Group K] [Group Γ] [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']

theorem GlobalTheory.GLp.OneLabel.eq_zero_of_mem_ker (ρ : Representation ℂ K U)
    (hfin : ∀ u, ∃ N : Subgroup K, N.FiniteIndex ∧ ∀ k ∈ N, ρ k u = u)
    (v : U) (hv : ∀ k, ρ k v = v) (h0 : v ∈ Representation.Coinvariants.ker ρ) : v = 0 := by sorry
