-- Prove2me | Theorems.hex_74.hex_ba.Thm_GlobalTheory_T_holomorphicRestrictionSubalgebraFrameDomain_isDomain
-- name    : GlobalTheory.T.holomorphicRestrictionSubalgebraFrameDomain_isDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:51:47.906403+00:00
-- url     : https://prove2.me/theorems/74baf002-8e86-5954-afc8-35a47457f0d1
-- title:
--   T: holomorphic Restriction Subalgebra Frame Domain is Domain
-- statement:
--   The T construction uses the holomorphic Restriction Subalgebra Frame Domain is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicRestrictionSubalgebraFrameDomainIsDomStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicRestrictionSubalgebraFrameDomainIsDomStatement.lean#L6-L7

import Mathlib
import Definitions.hex_97.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicRestrictionSubalgebraFrameDomainIsDom
import Definitions.hex_d1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResRdApply
import Definitions.hex_d1.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicRestrictionSubalgebraFrameDomainIsDomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphicRestrictionSubalgebraFrameDomain_isDomain : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), X.dom.Nonempty → IsDomain (GlobalTheory.FlatPair.holAlg X) := by sorry
