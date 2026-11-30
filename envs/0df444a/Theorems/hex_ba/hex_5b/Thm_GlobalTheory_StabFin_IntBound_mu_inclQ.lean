-- Prove2me | Theorems.hex_ba.hex_5b.Thm_GlobalTheory_StabFin_IntBound_mu_inclQ
-- name    : GlobalTheory.StabFin.IntBound.mu_inclQ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:32.375859+00:00
-- url     : https://prove2.me/theorems/ba5b2128-93ae-5da6-99dd-3786dc4f99fe
-- title:
--   Int Bound: mu incl Q
-- statement:
--   The Int Bound construction uses the mu incl Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorMapEigenvalueNormBound.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorMapEigenvalueNormBound.lean#L20-L23

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_46.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorMapEigenvalueNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.StabFin GlobalTheory.StabFin.IntBound
variable (p : ℕ) [Fact p.Prime] (Kw : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)

theorem GlobalTheory.StabFin.IntBound.mu_inclQ (b : Qr p r) : mu p Kw r (inclQ p Kw r b) = (b : PadicAlgCl p) := by sorry
