-- Prove2me | Theorems.hex_b9.hex_24.Thm_GlobalTheory_FiniteHermitian_exists_of_glue
-- name    : GlobalTheory.FiniteHermitian.exists_of_glue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:32:52.496182+00:00
-- url     : https://prove2.me/theorems/b9243012-d366-5ef7-a17c-659ad6f7a52a
-- title:
--   Finite Hermitian: exists of glue
-- statement:
--   The Finite Hermitian construction uses the exists of glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L67-L81

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.FiniteHermitian

theorem GlobalTheory.FiniteHermitian.exists_of_glue {R : Type} [CommRing R] (s : R →+* R) (e : R)
    (he : IsIdempotentElem e) (hse : s e = e) {n : ℕ} (Q A B : Matrix (Fin n) (Fin n) R)
    (hA : (1 - e) • ((A.map s).transpose * Q * A) = (1 - e) • (1 : Matrix (Fin n) (Fin n) R))
    (hB : e • ((B.map s).transpose * Q * B) = e • (1 : Matrix (Fin n) (Fin n) R)) :
    ∃ a : Matrix (Fin n) (Fin n) R, (a.map s).transpose * Q * a = 1 := by sorry
