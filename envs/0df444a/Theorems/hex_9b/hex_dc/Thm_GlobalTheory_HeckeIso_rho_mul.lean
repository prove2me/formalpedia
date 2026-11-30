-- Prove2me | Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul
-- name    : GlobalTheory.HeckeIso.rho_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:48:16.126017+00:00
-- url     : https://prove2.me/theorems/9bdc2175-36eb-49a3-9cbc-62a94f7fcf38
-- title:
--   Hecke Iso: rho mul
-- statement:
--   The Hecke Iso construction uses the rho mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L176-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L176-L176

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}

theorem GlobalTheory.HeckeIso.rho_mul (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by sorry
