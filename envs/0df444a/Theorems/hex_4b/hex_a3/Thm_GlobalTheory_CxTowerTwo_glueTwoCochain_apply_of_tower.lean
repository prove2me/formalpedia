-- Prove2me | Theorems.hex_4b.hex_a3.Thm_GlobalTheory_CxTowerTwo_glueTwoCochain_apply_of_tower
-- name    : GlobalTheory.CxTowerTwo.glueTwoCochain_apply_of_tower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:41:09.086961+00:00
-- url     : https://prove2.me/theorems/4ba30bf8-c934-5309-9c06-3724a2cf1475
-- title:
--   Cx Tower Two: glue Two Cochain apply of tower
-- statement:
--   The Cx Tower Two construction uses the glue Two Cochain apply of tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L211-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L211-L234

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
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
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C : Type u} [Category.{0} C] {Q : ℕ → ObjectProperty C}
variable (hQ : ∀ m n T, m ≤ n → Q m T → Q n T) (hex : ∀ T, ∃ n, Q n T) (M : Coef C)

theorem GlobalTheory.CxTowerTwo.glueTwoCochain_apply_of_tower (g : ∀ n, (M.res (Q n).ι).c2)
    (hc : ∀ n (T T' T'' : C) (φ : T ⟶ T') (ψ : T' ⟶ T'') (h : Q n T) (h' : Q n T') (h'' : Q n T'')
      (k : Q (n + 1) T) (k' : Q (n + 1) T') (k'' : Q (n + 1) T''),
      g (n + 1) ⟨T, k⟩ ⟨T', k'⟩ ⟨T'', k''⟩ (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ) =
        g n ⟨T, h⟩ ⟨T', h'⟩ ⟨T'', h''⟩ (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ))
    (m : ℕ) (T T' T'' : C) (φ : T ⟶ T') (ψ : T' ⟶ T'') (h : Q m T) (h' : Q m T') (h'' : Q m T'') :
    glue2 hQ hex M g T T' T'' φ ψ =
      g m ⟨T, h⟩ ⟨T', h'⟩ ⟨T'', h''⟩ (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ) := by sorry
