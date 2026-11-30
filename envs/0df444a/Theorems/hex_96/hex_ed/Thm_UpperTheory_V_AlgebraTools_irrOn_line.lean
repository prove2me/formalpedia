-- Prove2me | Theorems.hex_96.hex_ed.Thm_UpperTheory_V_AlgebraTools_irrOn_line
-- name    : UpperTheory.V.AlgebraTools.irrOn_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:18.1956+00:00
-- url     : https://prove2.me/theorems/96eda7f1-8148-47e8-bdc2-65ba7dc17f45
-- title:
--   Algebra Tools: irr On line
-- statement:
--   The Algebra Tools construction uses the irr On line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L42-L43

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

theorem UpperTheory.V.AlgebraTools.irrOn_line (ρ : Representation k G k) (H : Subgroup G) : IrrOn ρ H := by sorry
