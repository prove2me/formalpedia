-- Prove2me | Theorems.hex_a3.hex_07.Thm_GlobalTheory_FlagBasis_GramLift_flagGram_neg
-- name    : GlobalTheory.FlagBasis.GramLift.flagGram_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:16:37.941476+00:00
-- url     : https://prove2.me/theorems/a307a016-9494-5e61-b2c8-9fe51f9c125f
-- title:
--   Gram Lift: flag Gram neg
-- statement:
--   The Gram Lift construction uses the flag Gram neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L120-L121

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
variable {R : Type} [CommRing R] {n ρ k : ℕ} {i j : Fin n}

theorem GlobalTheory.FlagBasis.GramLift.flagGram_neg (h : j.val = dualIdx ρ k i.val) (h' : i.val = ρ + k) : flagGram R n ρ k i j = -1 := by sorry
