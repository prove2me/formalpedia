-- Prove2me | Theorems.hex_6c.hex_9c.Thm_GlobalTheory_FiniteHermitian_exists_mod_idempotent
-- name    : GlobalTheory.FiniteHermitian.exists_mod_idempotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:42.369691+00:00
-- url     : https://prove2.me/theorems/6c9c04ab-f98e-5260-9e23-0863dcfe1b4c
-- title:
--   Finite Hermitian: exists mod idempotent
-- statement:
--   The Finite Hermitian construction uses the exists mod idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L89-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L89-L147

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

theorem GlobalTheory.FiniteHermitian.exists_mod_idempotent {R : Type} [CommRing R] (s : R →+* R) (hs : ∀ x, s (s x) = x)
    (hτ : ∃ τ : R, τ + s τ = 1) (hn : ∀ u : R, IsUnit u → s u = u → ∃ x : R, s x * x = u)
    (e : R) (he : IsIdempotentElem e) (hse : s e = e)
    (ih : HasOrthonormal (R ⧸ Ideal.span {e}))
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) R) (hQ : (Q.map s).transpose = Q) (hu : IsUnit Q) :
    ∃ A : Matrix (Fin n) (Fin n) R,
      (1 - e) • ((A.map s).transpose * Q * A) = (1 - e) • (1 : Matrix (Fin n) (Fin n) R) := by sorry
