-- Prove2me | Theorems.hex_b5.hex_56.Thm_GroundTheory_Automorphic_Spherical_exists_perm_of_evalAt_eq
-- name    : GroundTheory.Automorphic.Spherical.exists_perm_of_evalAt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:00.425455+00:00
-- url     : https://prove2.me/theorems/b5569d44-980a-573a-be80-30b23782f439
-- title:
--   Spherical: exists perm of eval At eq
-- statement:
--   The Spherical construction uses the exists perm of eval At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean#L38-L54

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.exists_perm_of_evalAt_eq {z z' : Fin n → ℂˣ}
    (h : ∀ p ∈ symmetricLaurent n, evalAt z p = evalAt z' p) :
    ∃ σ : Equiv.Perm (Fin n), z' = z ∘ σ := by sorry
