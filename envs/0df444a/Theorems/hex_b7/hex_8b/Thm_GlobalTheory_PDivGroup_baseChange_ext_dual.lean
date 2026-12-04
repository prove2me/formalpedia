-- Prove2me | Theorems.hex_b7.hex_8b.Thm_GlobalTheory_PDivGroup_baseChange_ext_dual
-- name    : GlobalTheory.PDivGroup.baseChange_ext_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:30.163146+00:00
-- url     : https://prove2.me/theorems/b78b6391-9e80-56e8-86b0-131f400ad3e0
-- title:
--   PDiv Group: base Change ext dual
-- statement:
--   The PDiv Group construction uses the base Change ext dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobTwistBaseChangeHomApp.lean#L142-L152

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange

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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O''] [Algebra O O']
  {G : PDivGroup p O}
variable [Fact p.Prime]

theorem GlobalTheory.PDivGroup.baseChange_ext_dual (n : ℕ) {x y : (G.baseChange O').A n}
    (h : ∀ χ : CartierDual O (G.A n),
      ((PerfdLat.dualBaseChange O' G).hom.app n ((G.dual.toBase O').app n χ)).ofConv x =
      ((PerfdLat.dualBaseChange O' G).hom.app n ((G.dual.toBase O').app n χ)).ofConv y) : x = y := by sorry
