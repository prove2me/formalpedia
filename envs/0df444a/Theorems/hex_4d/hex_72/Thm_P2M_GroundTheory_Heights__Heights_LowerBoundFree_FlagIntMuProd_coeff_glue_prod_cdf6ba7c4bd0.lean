-- Prove2me | Theorems.hex_4d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_coeff_glue_prod_cdf6ba7c4bd0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_coeff_glue_prod_cdf6ba7c4bd0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:49:49.628796+00:00
-- url     : https://prove2.me/theorems/4d72f17c-f3e3-4237-bac1-ff6d6f343923
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod coeff glue prod cdf6ba7c4bd0: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod coeff glue prod cdf6ba7c4bd0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod coeff glue prod cdf6ba7c4bd0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod coeff glue prod cdf6ba7c4bd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L46-L64

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_coeff_glue_prod_cdf6ba7c4bd0 (r : Ψ → MvPolynomial (Fin N) ℚ) (d : Ψ → (Fin N →₀ ℕ)) :
    coeff (glue d) (∏ τ, rename (sliceEmb τ) (r τ)) = ∏ τ, coeff (d τ) (r τ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«coeff_glue_prod» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_coeff_glue_prod_cdf6ba7c4bd0
