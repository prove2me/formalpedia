-- Prove2me | Theorems.hex_ca.hex_ab.Thm_GlobalTheory_StabFin_toQr_fst_entry
-- name    : GlobalTheory.StabFin.toQr_fst_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:10:34.748812+00:00
-- url     : https://prove2.me/theorems/caab7bd5-f21d-5e5e-a4c4-d41056278e55
-- title:
--   Stab Fin: to Qr fst entry
-- statement:
--   The Stab Fin construction uses the to Qr fst entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianOneByOneIsScalar.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianOneByOneIsScalar.lean#L15-L25

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianOneByOneIsScalar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.StabFin

theorem GlobalTheory.StabFin.toQr_fst_entry {p : ℕ} [Fact p.Prime] {G : HTGroup p} (P : Pair G) (r : ℕ) (z : Gr G r) (w : P.cent) :
    (((P.toQr r z w).1 : GL (Fin 1) (Qr p r)) : Matrix (Fin 1) (Fin 1) (Qr p r)) 0 0 =
      algebraMap ℚ_[p] (Qr p r) ((((w : G.Cˣ × ℚˣ).2 : ℚ) : ℚ_[p])) := by sorry
