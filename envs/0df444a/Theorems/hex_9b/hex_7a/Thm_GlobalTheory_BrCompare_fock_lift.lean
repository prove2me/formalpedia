-- Prove2me | Theorems.hex_9b.hex_7a.Thm_GlobalTheory_BrCompare_fock_lift
-- name    : GlobalTheory.BrCompare.fock_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:25.678677+00:00
-- url     : https://prove2.me/theorems/9b7a16d5-3d9e-53f2-b7a7-f6ecf21e921f
-- title:
--   Br Compare: fock lift
-- statement:
--   The Br Compare construction uses the fock lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BranchingAdmissibleFacts.lean#L342-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BranchingAdmissibleFacts.lean#L342-L386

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem GlobalTheory.BrCompare.fock_lift {lam sg : Fin n → ℕ} (hI : Interlace (lamZ lam) (fun i => (sg i : ℤ))) (ℓ : List ℤ)
    (hℓ : ∀ u ∈ bmList lam sg, u ∈ ℓ) {f : MvPolynomial (Fin n × Fin n) K} (hf : f ∈ dualWeyl K n n sg) {G : BP K n}
    (hG : bmLift K n lam (fun s => lam s - sg s) f G) (x : BP K n) (hx : x ∈ dualWeyl K (n + 1) n lam) :
    fockB x ((ℓ.map (rCap K n n)).prod G) * (fockB (hw K le_rfl sg) (hw K le_rfl sg) * (bfact fun s => lam s - sg s : K)) =
      (((ℓ.map (bmChi lam fun s => ((lam s - sg s : ℕ) : ℤ))).prod : ℤ) : K) * fockB (xiB K lam sg) (xiB K lam sg) *
        fockB x (zmon K n (fun s => lam s - sg s) * emb K n f) := by sorry
