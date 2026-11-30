-- Prove2me | Theorems.hex_6d.hex_39.Thm_UpperTheory_V_AlgebraTools_isIrreducible_iff
-- name    : UpperTheory.V.AlgebraTools.isIrreducible_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:23.683333+00:00
-- url     : https://prove2.me/theorems/6d39a142-5cbd-45aa-addc-ca5fbe9b3d62
-- title:
--   Algebra Tools: is Irreducible iff
-- statement:
--   The Algebra Tools construction uses the is Irreducible iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L24-L40

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem UpperTheory.V.AlgebraTools.isIrreducible_iff (ρ : Representation k G V) : ρ.IsIrreducible ↔ Nontrivial V ∧ IrrOn ρ ⊤ := by sorry
