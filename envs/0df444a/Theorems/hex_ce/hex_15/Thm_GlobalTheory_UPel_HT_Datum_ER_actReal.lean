-- Prove2me | Theorems.hex_ce.hex_15.Thm_GlobalTheory_UPel_HT_Datum_ER_actReal
-- name    : GlobalTheory.UPel.HT.Datum.ER_actReal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:04:04.793822+00:00
-- url     : https://prove2.me/theorems/ce1549e4-970e-5330-83d0-96bb024c80da
-- title:
--   Datum: ER act Real
-- statement:
--   The Datum construction uses the ER act Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfIsSemisimpleRing.lean#L134-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfIsSemisimpleRing.lean#L134-L144

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.UPel.HT.Datum.ER_actReal (D : Datum p) (x : D.O) (a c : ℝ ⊗[ℤ] D.La) :
    D.EF.baseChange ℝ (D.actReal x a) c = D.EF.baseChange ℝ a (D.actReal (D.star x).unop c) := by sorry
