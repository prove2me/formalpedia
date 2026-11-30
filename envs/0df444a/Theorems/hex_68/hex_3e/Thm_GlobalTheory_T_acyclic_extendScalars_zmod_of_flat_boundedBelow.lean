-- Prove2me | Theorems.hex_68.hex_3e.Thm_GlobalTheory_T_acyclic_extendScalars_zmod_of_flat_boundedBelow
-- name    : GlobalTheory.T.acyclic_extendScalars_zmod_of_flat_boundedBelow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:05:30.200257+00:00
-- url     : https://prove2.me/theorems/683eb3a5-d246-5387-89d3-33ce812bce6c
-- title:
--   T: acyclic extend Scalars zmod of flat bounded Below
-- statement:
--   The T construction uses the acyclic extend Scalars zmod of flat bounded Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcyclicExtendScalarsZmodOfFlatBoundedBelowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcyclicExtendScalarsZmodOfFlatBoundedBelowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicExtendScalarsZmodOfFlatBoundedBelow
import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicExtendScalarsZmodOfFlatBoundedBelowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.acyclic_extendScalars_zmod_of_flat_boundedBelow : ∀ (Q q : ℕ) [NeZero Q] (hq : q ∣ Q) (K : Cx (ZMod Q)) (a : ℤ) [K.IsStrictlyGE a], (∀ n, FlatS (K.X n)) → K.Acyclic → (extCx (ZMod.castHom hq (ZMod q)) K).Acyclic := by sorry
