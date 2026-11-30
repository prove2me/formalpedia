-- Prove2me | Theorems.hex_a5.hex_cd.Thm_LateralTheory_DivDb_SepPolyProof_univ_map_ev
-- name    : LateralTheory.DivDb.SepPolyProof.univ_map_ev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:39.881687+00:00
-- url     : https://prove2.me/theorems/a5cdff6f-6520-5f2a-a391-05c4b16a2a9d
-- title:
--   Sep Poly Proof: univ map ev
-- statement:
--   The Sep Poly Proof construction uses the univ map ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SepPolyProof.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SepPolyProof.lean#L9-L14

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.SepPolyProof

theorem LateralTheory.DivDb.SepPolyProof.univ_map_ev {C : Type} [Field C] {n : ℕ} (x : Mat C n) :
    (charpoly.univ C (Fin n)).map (MvPolynomial.eval (fun p : Fin n × Fin n => x p.1 p.2)) = x.charpoly := by sorry
