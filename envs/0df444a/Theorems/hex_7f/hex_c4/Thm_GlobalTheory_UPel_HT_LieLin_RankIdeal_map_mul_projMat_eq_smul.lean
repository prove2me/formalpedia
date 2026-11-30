-- Prove2me | Theorems.hex_7f.hex_c4.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_map_mul_projMat_eq_smul
-- name    : GlobalTheory.UPel.HT.LieLin.RankIdeal.map_mul_projMat_eq_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:04:23.274791+00:00
-- url     : https://prove2.me/theorems/7fc4158f-f4f5-55b9-a9ce-32f9c95495aa
-- title:
--   Rank Ideal: map mul proj Mat eq smul
-- statement:
--   The Rank Ideal construction uses the map mul proj Mat eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulEigenPartProjectionMatrixEqScalar.lean#L36-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulEigenPartProjectionMatrixEqScalar.lean#L36-L103

import Mathlib
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
import Definitions.hex_e1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulEigenPartProjectionMatrixEqScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal

theorem GlobalTheory.UPel.HT.LieLin.RankIdeal.map_mul_projMat_eq_smul (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R)
    (B : Type) [CommRing B] (βB : R →+* B) (n : ℕ) (M : 𝓞 D.F →+* Matrix (Fin n) (Fin n) B) (K : Type) [CommRing K]
    (g : B →+* K) :
    lieIdeal b βB M ≤ RingHom.ker g → ∀ (i : Fin D.a) (c : 𝓞 D.F),
      (M c).map g * (projMat b βB M i).map g = g (βB (b.t i c)) • (projMat b βB M i).map g := by sorry
