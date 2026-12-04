-- Prove2me | Theorems.hex_b4.hex_fc.Thm_GlobalTheory_T_traceDual_expansion_orbitLength
-- name    : GlobalTheory.T.traceDual_expansion_orbitLength
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:19:18.004578+00:00
-- url     : https://prove2.me/theorems/b4fc5ee1-7f87-5923-87d3-17572bd2d0b7
-- title:
--   T: trace Dual expansion orbit Length
-- statement:
--   The T construction uses the trace Dual expansion orbit Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceDualExpansionOrbitLengthStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceDualExpansionOrbitLengthStatement.lean#L9-L10

import Mathlib
import Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLength
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLengthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.traceDual_expansion_orbitLength : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p) (om oms : Fin (nP D p / 2) → MaximalUnramifiedExtension p), TrDual (nP D p) σ om oms → ∀ s t : ZMod (nP D p), s.val % 2 = t.val % 2 → ∑ k, σ^[s.val] (om k) * σ^[t.val] (oms k) = if s = t then 1 else 0 := by sorry
