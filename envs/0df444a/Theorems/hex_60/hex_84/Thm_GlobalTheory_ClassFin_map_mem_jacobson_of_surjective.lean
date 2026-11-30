-- Prove2me | Theorems.hex_60.hex_84.Thm_GlobalTheory_ClassFin_map_mem_jacobson_of_surjective
-- name    : GlobalTheory.ClassFin.map_mem_jacobson_of_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:17:51.875787+00:00
-- url     : https://prove2.me/theorems/6084957e-745d-4e2f-a3fb-a31121f8dfc4
-- title:
--   Class Fin: map mem jacobson of surjective
-- statement:
--   The Class Fin construction uses the map mem jacobson of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/InvariantSubspaceNotSemisimple.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/InvariantSubspaceNotSemisimple.lean#L31-L34

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_eb.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_InvariantSubspaceNotSemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.map_mem_jacobson_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) {b : R} (hb : b ∈ Ring.jacobson R) : f b ∈ Ring.jacobson S := by sorry
