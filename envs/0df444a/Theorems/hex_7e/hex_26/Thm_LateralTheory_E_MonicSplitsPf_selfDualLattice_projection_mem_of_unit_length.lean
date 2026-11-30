-- Prove2me | Theorems.hex_7e.hex_26.Thm_LateralTheory_E_MonicSplitsPf_selfDualLattice_projection_mem_of_unit_length
-- name    : LateralTheory.E.MonicSplitsPf.selfDualLattice_projection_mem_of_unit_length
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:13.198962+00:00
-- url     : https://prove2.me/theorems/7e26db0b-0fad-5b73-b40d-c3f6abbec359
-- title:
--   Monic Splits Pf: self Dual Lattice projection mem of unit length
-- statement:
--   The Monic Splits Pf construction uses the self Dual Lattice projection mem of unit length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MonicSplitsPf.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MonicSplitsPf.lean#L7-L27

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_f5.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_MonicSplitsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.MonicSplitsPf

theorem LateralTheory.E.MonicSplitsPf.selfDualLattice_projection_mem_of_unit_length (R : Type) [CommRing R] [IsDomain R] (hA : GlobalTheory.EtC.AIC R) :
    ∀ n : ℕ, ∀ p : Polynomial R, p.Monic → p.natDegree = n →
      ∃ s : Multiset R, p = (s.map fun a => X - C a).prod := by sorry
