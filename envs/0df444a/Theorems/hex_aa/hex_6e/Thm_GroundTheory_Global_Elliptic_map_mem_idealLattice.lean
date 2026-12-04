-- Prove2me | Theorems.hex_aa.hex_6e.Thm_GroundTheory_Global_Elliptic_map_mem_idealLattice
-- name    : GroundTheory.Global.Elliptic.map_mem_idealLattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:48:58.275509+00:00
-- url     : https://prove2.me/theorems/aa6e74f1-53a8-5c2e-a9f9-d3d8a9d84fdc
-- title:
--   Elliptic: map mem ideal Lattice
-- statement:
--   The Elliptic construction uses the map mem ideal Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L21-L23

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)

theorem GroundTheory.Global.Elliptic.map_mem_idealLattice {I : FractionalIdeal (𝓞 K)⁰ K} {x : K} (hx : x ∈ I) :
    σ x ∈ idealLattice σ I := by sorry
