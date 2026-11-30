-- Prove2me | Theorems.hex_cd.hex_7f.Thm_GlobalTheory_PD_ResVan_prod_exp
-- name    : GlobalTheory.PD.ResVan.prod_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:30.975812+00:00
-- url     : https://prove2.me/theorems/cd7ffb64-13e4-5280-9ac2-dab863c357bf
-- title:
--   Res Van: prod exp
-- statement:
--   The Res Van construction uses the prod exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFunctionalVanishesOnOmegaForms.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFunctionalVanishesOnOmegaForms.lean#L40-L51

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdZpowAdd
import Definitions.hex_51.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFunctionalVanishesOnOmegaForms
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
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.ResVan
variable {F : Type} [Field F] {d : ℕ}

theorem GlobalTheory.PD.ResVan.prod_exp (x : Fin (d + 1) → F) (hx : ∀ i, x i ≠ 0) (i0 : Fin (d + 1)) :
    (∏ j, x j ^ ((1 : ℤ) - if j = i0 then ((d : ℤ) + 1) else 0)) * ∏ j, x i0 / x j = 1 := by sorry
