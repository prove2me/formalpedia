-- Prove2me | Theorems.hex_d3.hex_4d.Thm_GlobalTheory_TotDisjUnlinked_absPow_val_eq_zpow
-- name    : GlobalTheory.TotDisjUnlinked.absPow_val_eq_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:07:55.723664+00:00
-- url     : https://prove2.me/theorems/d34d20ea-502a-51a4-8c59-bb8b8762bd63
-- title:
--   Tot Disj Unlinked: abs Pow val eq zpow
-- statement:
--   The Tot Disj Unlinked construction uses the abs Pow val eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsPowValEqZpow.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsPowValEqZpow.lean#L14-L23

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_14.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsPowValEqZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.TotDisjUnlinked
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TotDisjUnlinked.absPow_val_eq_zpow (s : ℂ) (x : kˣ) :
    (absPow k s x : ℂ) = ((resCard k : ℂ) ^ (-s)) ^ (SmGL.ord k x : ℤ) := by sorry
