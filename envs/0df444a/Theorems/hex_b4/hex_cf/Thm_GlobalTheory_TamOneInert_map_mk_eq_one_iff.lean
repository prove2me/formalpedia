-- Prove2me | Theorems.hex_b4.hex_cf.Thm_GlobalTheory_TamOneInert_map_mk_eq_one_iff
-- name    : GlobalTheory.TamOneInert.map_mk_eq_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:16.954417+00:00
-- url     : https://prove2.me/theorems/b4cfd9db-b8a1-5998-aa03-cc9464ecd725
-- title:
--   Tam One Inert: map mk eq one iff
-- statement:
--   The Tam One Inert construction uses the map mk eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardReductionUnitaryEqSuMat.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardReductionUnitaryEqSuMat.lean#L8-L26

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardReductionUnitaryEqSuMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOneInert

theorem GlobalTheory.TamOneInert.map_mk_eq_one_iff {R : Type} [CommRing R] (I : Ideal R) {r : ℕ} (M : Matrix (Fin r) (Fin r) R) :
    M.map (Ideal.Quotient.mk I) = 1 ↔ ∀ a b, (M - 1) a b ∈ I := by sorry
