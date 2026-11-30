-- Prove2me | Theorems.hex_c7.hex_75.Thm_GlobalTheory_KeyOriginBaseChangeCons_mem_originIdeal_iff
-- name    : GlobalTheory.KeyOriginBaseChangeCons.mem_originIdeal_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:06:58.53853+00:00
-- url     : https://prove2.me/theorems/c7759c7f-32f3-566b-9cb4-3488625b78e0
-- title:
--   Key Origin Base Change Cons: mem origin Ideal iff
-- statement:
--   The Key Origin Base Change Cons construction uses the mem origin Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseChangeRetract.lean#L36-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseChangeRetract.lean#L36-L56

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

theorem GlobalTheory.KeyOriginBaseChangeCons.mem_originIdeal_iff {R : Type} [CommRing R] [IsLocalRing R] (f : Polynomial R) :
    f ∈ GlobalTheory.KeyOriginCut.originIdeal R ↔ f.coeff 0 ∈ maximalIdeal R := by sorry
