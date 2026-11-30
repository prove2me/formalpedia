-- Prove2me | Theorems.hex_8c.hex_9f.Thm_GlobalTheory_CongTorsion_dvd_entries_of_pow_eq_one
-- name    : GlobalTheory.CongTorsion.dvd_entries_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:55:42.64837+00:00
-- url     : https://prove2.me/theorems/8c9f8d04-e549-4f2f-ad93-570fef6524f5
-- title:
--   Cong Torsion: dvd entries of pow eq one
-- statement:
--   The Cong Torsion construction uses the dvd entries of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalCongruencePrimePowTorsionFree.lean#L20-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalCongruencePrimePowTorsionFree.lean#L20-L55

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruencePrimePowTorsionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory GlobalTheory.CongTorsion
open Finset
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.CongTorsion.dvd_entries_of_pow_eq_one [IsDomain R] [IsLocalRing R] [CharZero R] {l p : ℕ} (hl : l.Prime)
    (hlu : ¬ IsUnit (l : R)) (hp : p.Prime) {t : R} (ht : (l : R) ^ 2 ∣ t) (ht0 : t ≠ 0)
    {z : Matrix (Fin a) (Fin a) R} (hz : (1 + t • z) ^ p = 1) (i j : Fin a) : (l : R) ∣ z i j := by sorry
