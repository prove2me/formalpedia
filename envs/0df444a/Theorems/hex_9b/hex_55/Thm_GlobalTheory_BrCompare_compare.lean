-- Prove2me | Theorems.hex_9b.hex_55.Thm_GlobalTheory_BrCompare_compare
-- name    : GlobalTheory.BrCompare.compare
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:04:13.379653+00:00
-- url     : https://prove2.me/theorems/9b5576e9-0d26-540f-aeed-b1224016469a
-- title:
--   Br Compare: compare
-- statement:
--   The Br Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BranchingAdmissibleFacts.lean#L753-L772
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BranchingAdmissibleFacts.lean#L753-L772

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStableStatement
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastRowTopComponentDualWeylEqMonomialMulStatement
import Definitions.hex_f2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModuleStatement
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacingStatement
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusionStatement
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficientStatement
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProductStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
open GlobalTheory.IndefiniteRowSideFullHecke Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.BranchFormula NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.BrCompare.compare :
    ((∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (N n : ℕ) (hN : N = n + 1)
      (lam : ι → DomWeight N) (sg : ι → DomWeight n), BrIntegral K hN lam sg) ↔ InterlacingNumerators.PTildeIntegral) ∧
    (∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (n : ℕ)
      (lam : ι → DomWeight (n + 1)) (sg : ι → DomWeight n),
      (PTildeAt K lam sg → BrIntegral K rfl lam sg) ∧
      ((n = 0 → ∀ τ, (lam τ).w (Fin.last n) = 0) → (BrIntegral K rfl lam sg ↔ PTildeAt K lam sg)) ∧
      (∀ τ, Br.Interlace rfl (lam τ) (sg τ) ↔ InterlacingNumerators.Interlace (lam τ) (sg τ)) ∧
      (∀ τ, SameShift (lam τ) (sg τ) ↔ InterlacingNumerators.EqualLast (lam τ) (sg τ) ∧ (n = 0 → (lam τ).w (Fin.last n) = 0)) ∧
      (∀ (M : Submodule (𝓞 K) (Fin n → K)) (t : K), InterlacingNumerators.extLat M t = sumLat rfl M t) ∧
      ((∀ τ, InterlacingNumerators.Interlace (lam τ) (sg τ)) → (∀ τ, InterlacingNumerators.EqualLast (lam τ) (sg τ)) →
        ∀ t : ι → K, InterlacingNumerators.pTilde lam sg t = brAt rfl lam sg t)) := by sorry
