-- Prove2me | Theorems.hex_55.hex_f1.Thm_Formalism_MainNotions_G_Joints_monomial_mem_Pol
-- name    : Formalism.MainNotions.G.Joints.monomial_mem_Pol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:17:33.198905+00:00
-- url     : https://prove2.me/theorems/55f1b212-24bd-431a-99ad-fb5b3ae7f803
-- title:
--   Joints: monomial mem Pol
-- statement:
--   The Joints construction uses the monomial mem Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1365-L1373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1365-L1373

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.Joints.monomial_mem_Pol (d : ι → ℕ) (m : ι × Fin r →₀ ℕ) (c : K) (h : ∀ i, multideg m i = d i) :
    (monomial m c : MvPolynomial (ι × Fin r) K) ∈ Pol K r d := by sorry
