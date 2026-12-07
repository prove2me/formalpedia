-- Prove2me | Theorems.hex_95.hex_53.Thm_GlobalTheory_IndLineGL_smul_of_equiv
-- name    : GlobalTheory.IndLineGL.smul_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:14.940643+00:00
-- url     : https://prove2.me/theorems/9553bc79-b22e-527e-baad-9773b8df0ee0
-- title:
--   Ind Line GL: smul of equiv
-- statement:
--   The Ind Line GL construction uses the smul of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSmoothDetPair.lean#L86-L90

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {G V V' Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.IndLineGL.smul_of_equiv {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} (φ : ρ.Equiv ρ') {z : G} {c : ℂ}
    (h : ∀ y, ρ' z y = c • y) (x : V) : ρ z x = c • x := by sorry
