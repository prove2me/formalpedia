-- Prove2me | Theorems.hex_69.hex_bd.Thm_GlobalTheory_DetInv_HTKer_finrank_ker_of_sat
-- name    : GlobalTheory.DetInv.HTKer.finrank_ker_of_sat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:19.788101+00:00
-- url     : https://prove2.me/theorems/69bd034f-7a77-5904-8934-85451aaa93f3
-- title:
--   HTKer: finrank ker of sat
-- statement:
--   The HTKer construction uses the finrank ker of sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTatePairingSandwich.lean#L50-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTatePairingSandwich.lean#L50-L69

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.HTKer

theorem GlobalTheory.DetInv.HTKer.finrank_ker_of_sat {O M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
    [Module.IsTorsionFree O M] (a b : M →ₗ[O] M)
    (H : ∀ y, a y = 0 ↔ ∃ c : O, c ≠ 0 ∧ ∃ m, c • y = b m) :
    Module.finrank O (LinearMap.ker a) = Module.finrank O (M ⧸ LinearMap.ker b) := by sorry
