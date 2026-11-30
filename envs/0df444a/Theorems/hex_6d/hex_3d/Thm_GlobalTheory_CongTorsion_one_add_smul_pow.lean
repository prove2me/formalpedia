-- Prove2me | Theorems.hex_6d.hex_3d.Thm_GlobalTheory_CongTorsion_one_add_smul_pow
-- name    : GlobalTheory.CongTorsion.one_add_smul_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:55:51.164905+00:00
-- url     : https://prove2.me/theorems/6d3dfba5-885e-59b6-a789-fc70c3e4728a
-- title:
--   Cong Torsion: one add smul pow
-- statement:
--   The Cong Torsion construction uses the one add smul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalCongruencePrimePowTorsionFree.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalCongruencePrimePowTorsionFree.lean#L11-L18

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

theorem GlobalTheory.CongTorsion.one_add_smul_pow (t : R) (z : Matrix (Fin a) (Fin a) R) (n : ℕ) :
    (1 + t • z) ^ n = 1 + t • ∑ m ∈ range n, t ^ m • ((n.choose (m + 1)) • z ^ (m + 1)) := by sorry
