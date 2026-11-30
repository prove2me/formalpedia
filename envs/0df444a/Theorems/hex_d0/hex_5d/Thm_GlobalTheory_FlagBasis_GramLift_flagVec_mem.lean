-- Prove2me | Theorems.hex_d0.hex_5d.Thm_GlobalTheory_FlagBasis_GramLift_flagVec_mem
-- name    : GlobalTheory.FlagBasis.GramLift.flagVec_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:34:42.332629+00:00
-- url     : https://prove2.me/theorems/d05d3ef5-120d-5022-9a29-f00873a0077b
-- title:
--   Gram Lift: flag Vec mem
-- statement:
--   The Gram Lift construction uses the flag Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L134-L141

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable {I : AutInst} {g : ℕ} {ρ k : ℕ} {e0 f0 : Fin ρ → VA I} {z0 : VA I} {bw bwd : Fin k → VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)}

theorem GlobalTheory.FlagBasis.GramLift.flagVec_mem (hR : IsRefFrame I g e0 f0 z0 bw bwd ew) (j : ℕ) (hj : j < 2 * ρ + k + 1) :
    flagVec e0 f0 z0 bw bwd j ∈ I.Lf := by sorry
