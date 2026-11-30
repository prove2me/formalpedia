-- Prove2me | Theorems.hex_c9.hex_c1.Thm_P2M_PositivityTheory_HtPt_Re_tn_stab__74cb8200f66e
-- name    : P2M_PositivityTheory_HtPt_Re_tn_stab__74cb8200f66e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:24.409778+00:00
-- url     : https://prove2.me/theorems/c9c14888-533d-495b-829b-737dec35d26f
-- title:
--   P2 M Positivity Theory Ht Pt Re tn stab  74cb8200f66e: P2 M Positivity Theory Ht Pt Re tn stab  74cb8200f66e
-- statement:
--   The P2 M Positivity Theory Ht Pt Re tn stab  74cb8200f66e construction uses the P2 M Positivity Theory Ht Pt Re tn stab  74cb8200f66e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReProd.lean#L133-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReProd.lean#L133-L142

import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix Kronecker
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {N₁ : Type} [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁]
  {N₂ : Type} [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂]

theorem P2M_PositivityTheory_HtPt_Re_tn_stab__74cb8200f66e (A₁ : HopfOrder (C := C) R N₁) (A₂ : HopfOrder (C := C) R N₂) :
    ∀ g ∈ tn A₁.carrier A₂.carrier,
      (fun z : N₁ × N₂ => g (0, z.2)) ∈ tn A₁.carrier A₂.carrier := by sorry

alias «PositivityTheory».«HtPt».«Re».«tn_stab₂» := P2M_PositivityTheory_HtPt_Re_tn_stab__74cb8200f66e
