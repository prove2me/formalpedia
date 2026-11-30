-- Prove2me | Theorems.hex_b0.hex_e1.Thm_GlobalTheory_addSubgroup_relIndex_split
-- name    : GlobalTheory.addSubgroup_relIndex_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:43.637602+00:00
-- url     : https://prove2.me/theorems/b0e1eb8c-8225-5b4b-9cc3-dad3a477d2ee
-- title:
--   Global Theory: add Subgroup rel Index split
-- statement:
--   The Global Theory construction uses the add Subgroup rel Index split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexMapMulRelIndexKer.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexMapMulRelIndexKer.lean#L7-L35

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_6a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapMulRelIndexKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory

theorem GlobalTheory.addSubgroup_relIndex_split {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (g : M →+ N) (a b : AddSubgroup M) (hab : a ≤ b) :
    a.relIndex b = (a.map g).relIndex (b.map g) * (a ⊓ g.ker).relIndex (b ⊓ g.ker) := by sorry
