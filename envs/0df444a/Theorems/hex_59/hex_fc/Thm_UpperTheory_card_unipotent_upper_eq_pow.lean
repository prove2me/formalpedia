-- Prove2me | Theorems.hex_59.hex_fc.Thm_UpperTheory_card_unipotent_upper_eq_pow
-- name    : UpperTheory.card_unipotent_upper_eq_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:26:39.593256+00:00
-- url     : https://prove2.me/theorems/59fcfa8d-38a9-57b0-add0-6f584ba9c7e9
-- title:
--   Upper Theory: card unipotent upper eq pow
-- statement:
--   The Upper Theory construction uses the card unipotent upper eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CardUnipotentUpperEqPow.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CardUnipotentUpperEqPow.lean#L63-L67

import Definitions.hex_c3.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_KirCusp
import Definitions.hex_0a.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CardUnipotentUpperEqPow
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.Z.Desc.V0

theorem UpperTheory.card_unipotent_upper_eq_pow :
    ∀ (R : Type) [CommRing R] [Finite R] (n : ℕ), ∃ j : ℕ, Nat.card (unipB R (Fin n)) = Nat.card R ^ j := by sorry
