-- Prove2me | Theorems.hex_77.hex_13.Thm_GlobalTheory_FiniteHermitian_exists_of_split
-- name    : GlobalTheory.FiniteHermitian.exists_of_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:32:55.547936+00:00
-- url     : https://prove2.me/theorems/7713cb01-c193-525a-b504-92036afde755
-- title:
--   Finite Hermitian: exists of split
-- statement:
--   The Finite Hermitian construction uses the exists of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L46-L65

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

theorem GlobalTheory.FiniteHermitian.exists_of_split {R : Type} [CommRing R] (s : R →+* R) (e : R)
    (he : IsIdempotentElem e) (hse : s e = 1 - e) {n : ℕ} (Q : Matrix (Fin n) (Fin n) R)
    (hQ : (Q.map s).transpose = Q) (hu : IsUnit Q) :
    ∃ a : Matrix (Fin n) (Fin n) R, (a.map s).transpose * Q * a = 1 := by sorry
