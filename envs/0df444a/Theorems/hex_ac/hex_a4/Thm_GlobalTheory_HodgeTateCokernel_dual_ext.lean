-- Prove2me | Theorems.hex_ac.hex_a4.Thm_GlobalTheory_HodgeTateCokernel_dual_ext
-- name    : GlobalTheory.HodgeTateCokernel.dual_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:39.073233+00:00
-- url     : https://prove2.me/theorems/aca47397-a795-5547-8f49-4a4291cea95d
-- title:
--   Hodge Tate Cokernel: dual ext
-- statement:
--   The Hodge Tate Cokernel construction uses the dual ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivGroupTateLieCompat.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivGroupTateLieCompat.lean#L40-L45

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivGroupTateLieCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.HodgeTateCokernel

theorem GlobalTheory.HodgeTateCokernel.dual_ext {O M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] {q : O} (hq : q ≠ 0)
    {s : Set M} (hs : ∀ w : M, q • w ∈ Submodule.span O s) {y z : Module.Dual O M}
    (h : ∀ m ∈ s, y m = z m) : y = z := by sorry
