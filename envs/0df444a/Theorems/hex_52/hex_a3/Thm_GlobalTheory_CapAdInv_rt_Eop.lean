-- Prove2me | Theorems.hex_52.hex_a3.Thm_GlobalTheory_CapAdInv_rt_Eop
-- name    : GlobalTheory.CapAdInv.rt_Eop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:07:08.904456+00:00
-- url     : https://prove2.me/theorems/52a3b358-ce74-5844-9604-388dc3b9328f
-- title:
--   Cap Ad Inv: rt Eop
-- statement:
--   The Cap Ad Inv construction uses the rt Eop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CapCommuteRtInfGL.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CapCommuteRtInfGL.lean#L91-L108

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_bf.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QminorSwapAdjacent
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Formalism.REAL
open GlobalTheory GlobalTheory.CapAdInv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CapAdInv.rt_Eop (y : GL (Fin a) (Cinf E)) (τ : E →+* ℂ) (i j : Fin a) :
    rt E a (infGL E a y) * Eop τ i j =
      (∑ k, ∑ l, (coord τ (y.val k i) * coord τ ((y⁻¹).val j l)) • Eop τ k l) * rt E a (infGL E a y) := by sorry
