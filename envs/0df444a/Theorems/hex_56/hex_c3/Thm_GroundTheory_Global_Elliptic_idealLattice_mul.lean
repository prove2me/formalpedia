-- Prove2me | Theorems.hex_56.hex_c3.Thm_GroundTheory_Global_Elliptic_idealLattice_mul
-- name    : GroundTheory.Global.Elliptic.idealLattice_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:34:14.589259+00:00
-- url     : https://prove2.me/theorems/56c346c4-4c1b-5b1e-8714-9e53ec4b7c77
-- title:
--   Elliptic: ideal Lattice mul
-- statement:
--   The Elliptic construction uses the ideal Lattice mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L30-L33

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

theorem GroundTheory.Global.Elliptic.idealLattice_mul (I J : FractionalIdeal (𝓞 K)⁰ K) :
    idealLattice σ (I * J) = idealLattice σ I * idealLattice σ J := by sorry
