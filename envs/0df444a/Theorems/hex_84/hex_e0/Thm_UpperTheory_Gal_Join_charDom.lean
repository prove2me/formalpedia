-- Prove2me | Theorems.hex_84.hex_e0.Thm_UpperTheory_Gal_Join_charDom
-- name    : UpperTheory.Gal.Join.charDom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T03:34:27.658315+00:00
-- url     : https://prove2.me/theorems/84e0eb28-bafc-580a-ac6e-a2a6a7a62b7f
-- title:
--   Join: char Dom
-- statement:
--   The Join construction uses the char Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/CharDom.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/CharDom.lean#L121-L130

import Definitions.hex_91.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceQuot
import Definitions.hex_b9.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_CharDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open scoped Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Join
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem UpperTheory.Gal.Join.charDom : CharDom := by sorry
