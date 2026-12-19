-- Prove2me | Theorems.hex_d7.hex_bc.Thm_GlobalTheory_Ord2_GwCard_exists_card_ker_pow_le
-- name    : GlobalTheory.Ord2.GwCard.exists_card_ker_pow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:11:28.441587+00:00
-- url     : https://prove2.me/theorems/d7bc175f-c345-5af9-af1b-5787c67a3cc0
-- title:
--   Gw Card: exists card ker pow le
-- statement:
--   The Gw Card construction uses the exists card ker pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGaloisInvariantsOrdinaryRankTwoModPowBounded.lean#L69-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGaloisInvariantsOrdinaryRankTwoModPowBounded.lean#L69-L98

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_8d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommutatorDetNonzero
import Definitions.hex_c8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGaloisInvariantsOrdinaryRankTwoModPowBounded
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwCard
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.GwCard.exists_card_ker_pow_le (c : Coef l) (k : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Nat.card (AddMonoidHom.mulLeft (((l : ℕ) : Qn c n) ^ k)).ker ≤ B := by sorry
