-- Prove2me | Theorems.hex_ad.hex_a4.Thm_LateralTheory_E_LeafIntClosureAlgPf_ringKrullDim_intClosure
-- name    : LateralTheory.E.LeafIntClosureAlgPf.ringKrullDim_intClosure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:57:34.407657+00:00
-- url     : https://prove2.me/theorems/ada42222-404b-4cdb-be52-c5160f40c2e6
-- title:
--   Leaf Int Closure Alg Pf: ring Krull Dim int Closure
-- statement:
--   The Leaf Int Closure Alg Pf construction uses the ring Krull Dim int Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafIntClosureAlgPf.lean#L65-L71

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_a1.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LeafIntClosureAlgPf
open LateralTheory.E.LeafNormalModelPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L]

theorem LateralTheory.E.LeafIntClosureAlgPf.ringKrullDim_intClosure (u : L) (hu : Transcendental Ω u) :
    ringKrullDim (integralClosure (Algebra.adjoin Ω {u}) L) = 1 := by sorry
