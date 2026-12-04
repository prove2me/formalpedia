-- Prove2me | Theorems.hex_c1.hex_30.Thm_GlobalTheory_CobSwap_hasSubst_swapVars
-- name    : GlobalTheory.CobSwap.hasSubst_swapVars
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:22.352152+00:00
-- url     : https://prove2.me/theorems/c1302c22-0069-5c8c-978e-c03c59912271
-- title:
--   Cob Swap: has Subst swap Vars
-- statement:
--   The Cob Swap construction uses the has Subst swap Vars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapVariableGroupsFormalGroupLawCoboundaryOneCom.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapVariableGroupsFormalGroupLawCoboundaryOneCom.lean#L6-L9

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapVariableGroupsFormalGroupLawCoboundaryOneCom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CobSwap

theorem GlobalTheory.CobSwap.hasSubst_swapVars {R : Type} [CommRing R] {d : ℕ} :
    HasSubst (Sum.elim (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R))
      (fun i => X (Sum.inl i))) := by sorry
