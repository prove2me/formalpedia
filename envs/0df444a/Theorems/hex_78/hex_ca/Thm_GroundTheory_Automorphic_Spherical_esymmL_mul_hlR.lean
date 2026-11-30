-- Prove2me | Theorems.hex_78.hex_ca.Thm_GroundTheory_Automorphic_Spherical_esymmL_mul_hlR
-- name    : GroundTheory.Automorphic.Spherical.esymmL_mul_hlR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:56.717585+00:00
-- url     : https://prove2.me/theorems/78ca9314-2a34-57d2-be92-17f7f685dbb9
-- title:
--   Spherical: esymm L mul hl R
-- statement:
--   The Spherical construction uses the esymm L mul hl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L387-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L387-L389

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.esymmL_mul_hlR (t : ℂ) (r : ℕ) (l : Fin n → ℤ) :
    esymmL n r * hlR t l = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, hlR t (l + lamS S) := by sorry
