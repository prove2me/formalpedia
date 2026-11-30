-- Prove2me | Theorems.hex_c3.hex_f9.Thm_GlobalTheory_QFam_SzRing_lam_toAlg_mem
-- name    : GlobalTheory.QFam.SzRing.lam_toAlg_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:48:09.398204+00:00
-- url     : https://prove2.me/theorems/c3f94b3d-8d6a-5c12-81bc-87a11c23143a
-- title:
--   Sz Ring: lam to Alg mem
-- statement:
--   The Sz Ring construction uses the lam to Alg mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegrallyClosedPadicIntegralSubring.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegrallyClosedPadicIntegralSubring.lean#L37-L40

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_6b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegrallyClosedPadicIntegralSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal (Sz)
open Polynomial
open GlobalTheory GlobalTheory.QFam GlobalTheory.QFam.SzRing
variable (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l])

theorem GlobalTheory.QFam.SzRing.lam_toAlg_mem (r : szRing l lam) : (lam.comp (toAlg l lam)) r ∈ (nval l).integer := by sorry
