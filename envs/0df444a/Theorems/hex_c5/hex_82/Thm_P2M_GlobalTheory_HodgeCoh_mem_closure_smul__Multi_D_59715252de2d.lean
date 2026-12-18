-- Prove2me | Theorems.hex_c5.hex_82.Thm_P2M_GlobalTheory_HodgeCoh_mem_closure_smul__Multi_D_59715252de2d
-- name    : P2M_GlobalTheory_HodgeCoh_mem_closure_smul__Multi_D_59715252de2d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:14:57.884147+00:00
-- url     : https://prove2.me/theorems/c582fe7b-c531-57f8-8403-142d89af8ce3
-- title:
--   P2 M Global Theory Hodge Coh mem closure smul  Multi D 59715252de2d: P2 M Global Theory Hodge Coh mem closure smul  Multi D 59715252de2d
-- statement:
--   The P2 M Global Theory Hodge Coh mem closure smul  Multi D 59715252de2d construction uses the P2 M Global Theory Hodge Coh mem closure smul  Multi D 59715252de2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericGermDifferentialFormPullbackDominant.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericGermDifferentialFormPullbackDominant.lean#L13-L46

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GermSecRestrictGlobalAlgebraMap
import Definitions.hex_7a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormPullbackDominant
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR

theorem P2M_GlobalTheory_HodgeCoh_mem_closure_smul__Multi_D_59715252de2d (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (z : DR k B) :
    z ∈ AddSubgroup.closure {w : DR k B | ∃ (q : ℕ) (c : B) (v : Fin q → B),
      w = c • ExteriorAlgebra.ιMulti B q (fun i => D k B (v i))} := by sorry

alias «GlobalTheory».«HodgeCoh».«mem_closure_smul_ιMulti_D» := P2M_GlobalTheory_HodgeCoh_mem_closure_smul__Multi_D_59715252de2d
