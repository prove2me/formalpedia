-- Prove2me | Theorems.hex_be.hex_f9.Thm_GlobalTheory_KeyOriginBaseChangeCons_one_tmul_algebraMap
-- name    : GlobalTheory.KeyOriginBaseChangeCons.one_tmul_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:06:49.974122+00:00
-- url     : https://prove2.me/theorems/bef9d9a9-0f79-5403-a6d4-b9ce4ee116cf
-- title:
--   Key Origin Base Change Cons: one tmul algebra Map
-- statement:
--   The Key Origin Base Change Cons construction uses the one tmul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseChangeRetract.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseChangeRetract.lean#L27-L30

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensorAlt
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBaseChangeCons

theorem GlobalTheory.KeyOriginBaseChangeCons.one_tmul_algebraMap {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (r : R) :
    (1 : S) ⊗ₜ[R] algebraMap R B r = algebraMap R S r ⊗ₜ[R] (1 : B) := by sorry
