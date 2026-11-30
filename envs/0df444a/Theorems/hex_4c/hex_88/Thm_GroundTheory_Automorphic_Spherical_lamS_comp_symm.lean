-- Prove2me | Theorems.hex_4c.hex_88.Thm_GroundTheory_Automorphic_Spherical_lamS_comp_symm
-- name    : GroundTheory.Automorphic.Spherical.lamS_comp_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:31:50.663507+00:00
-- url     : https://prove2.me/theorems/4c88da73-9283-5e66-839c-f8f33a346323
-- title:
--   Spherical: lam S comp symm
-- statement:
--   The Spherical construction uses the lam S comp symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L323-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L323-L326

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

theorem GroundTheory.Automorphic.Spherical.lamS_comp_symm (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    lamS S ∘ σ.symm = lamS (S.map σ.toEmbedding) := by sorry
