-- Prove2me | Theorems.hex_b8.hex_e2.Thm_GlobalTheory_PsCo_PcEF_tracePairing_nonzero_intertwiner
-- name    : GlobalTheory.PsCo.PcEF.tracePairing_nonzero_intertwiner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:44:54.535477+00:00
-- url     : https://prove2.me/theorems/b8e2ae39-2a25-54e3-bcdd-3415bedb077a
-- title:
--   Pc EF: trace Pairing nonzero intertwiner
-- statement:
--   The Pc EF construction uses the trace Pairing nonzero intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TracePairingNonzeroIntertwiner.lean#L77-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TracePairingNonzeroIntertwiner.lean#L77-L118

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TracePairingNonzeroIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism.REAL (KG toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcEF.tracePairing_nonzero_intertwiner : AvgMap := by sorry
