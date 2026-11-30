-- Prove2me | Theorems.hex_61.hex_f8.Thm_GlobalTheory_FlagBasis_GramLift_middle
-- name    : GlobalTheory.FlagBasis.GramLift.middle
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:16:44.41622+00:00
-- url     : https://prove2.me/theorems/61f87dc2-660d-5a58-9642-46ff5b318e8f
-- title:
--   Gram Lift: middle
-- statement:
--   The Gram Lift construction uses the middle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L59-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L59-L85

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
variable (I : AutInst) (g : ℕ)

theorem GlobalTheory.FlagBasis.GramLift.middle {k : ℕ} {bw bwd : Fin k → VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} (horth : ew * sigA I ew = 0)
    (hbw : ∀ i, bw i = ew • bw i) (hbwd : ∀ i, bwd i = sigA I ew • bwd i)
    (hdual : ∀ i j, ZMod' I g (hA I (bwd i) (bw j) - if i = j then ew else 0))
    (hsum : ZMod' I g (1 - ew - sigA I ew)) (l m : Fin k) :
    ZMod' I g (hA I (bw l + bwd l.rev) (bw m + bwd m.rev) - if m = l.rev then 1 else 0) := by sorry
