-- Prove2me | Theorems.hex_b9.hex_37.Thm_P2M_FubiniStudyChowHeightFormula__Adr_e_succ_mem_aug_b6ba72038a9e
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_e_succ_mem_aug_b6ba72038a9e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:09:17.473868+00:00
-- url     : https://prove2.me/theorems/b937c2ee-8fcd-5c13-923c-53cf488ea705
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr e succ mem aug b6ba72038a9e: P2 M Fubini Study Chow Height Formula  Adr e succ mem aug b6ba72038a9e
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr e succ mem aug b6ba72038a9e construction uses the P2 M Fubini Study Chow Height Formula  Adr e succ mem aug b6ba72038a9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsLiftAndAug.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsLiftAndAug.lean#L14-L14

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_7e.hex_51.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsLiftAndAug
import Theorems.hex_92.hex_14.Thm_GlobalTheory_PDA_PDPoly_e_succ_mem_aug

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_e_succ_mem_aug_b6ba72038a9e (Q : PDPoly B) (n : ℕ) : Q.e (n + 1) ∈ Q.aug := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«e_succ_mem_aug» := P2M_FubiniStudyChowHeightFormula__Adr_e_succ_mem_aug_b6ba72038a9e
