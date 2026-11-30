-- Prove2me | Theorems.hex_96.hex_e2.Thm_GlobalTheory_etale_adjoinRoot_X_pow_sub_C
-- name    : GlobalTheory.etale_adjoinRoot_X_pow_sub_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:27.124538+00:00
-- url     : https://prove2.me/theorems/96e22bd7-c1a4-426e-93f6-993a9236e4c4
-- title:
--   Global Theory: etale adjoin Root X pow sub C
-- statement:
--   The Global Theory construction uses the etale adjoin Root X pow sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAdjoinRootXPowSubC.lean#L6-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAdjoinRootXPowSubC.lean#L6-L32

import Mathlib
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinRootXPowSubC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory

theorem GlobalTheory.etale_adjoinRoot_X_pow_sub_C : ∀ (R : Type) [CommRing R] (n : ℕ) (u : R), IsUnit (n : R) →
    IsUnit u → Algebra.Etale R (AdjoinRoot (Polynomial.X ^ n - Polynomial.C u : Polynomial R)) := by sorry
