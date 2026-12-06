-- Prove2me | Theorems.hex_9e.hex_25.Thm_GlobalTheory_FiniteHermitian_cT_comb
-- name    : GlobalTheory.FiniteHermitian.cT_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:08:16.116668+00:00
-- url     : https://prove2.me/theorems/9e25b1a2-a84a-5518-b8b6-8ac49b5433cd
-- title:
--   Finite Hermitian: c T comb
-- statement:
--   The Finite Hermitian construction uses the c T comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L40-L44

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.FiniteHermitian.cT_comb {R : Type} [CommRing R] (s : R →+* R) {n : ℕ} (c d : R)
    (A B : Matrix (Fin n) (Fin n) R) :
    ((c • A + d • B).map s).transpose = s c • (A.map s).transpose + s d • (B.map s).transpose := by sorry
