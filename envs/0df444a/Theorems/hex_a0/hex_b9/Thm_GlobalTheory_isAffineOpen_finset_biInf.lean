-- Prove2me | Theorems.hex_a0.hex_b9.Thm_GlobalTheory_isAffineOpen_finset_biInf
-- name    : GlobalTheory.isAffineOpen_finset_biInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:30:27.155149+00:00
-- url     : https://prove2.me/theorems/a0b90f7c-3e9d-55f4-a49b-f06e66610c60
-- title:
--   Global Theory: is Affine Open finset bi Inf
-- statement:
--   The Global Theory construction uses the is Affine Open finset bi Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L27-L30

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}

theorem GlobalTheory.isAffineOpen_finset_biInf [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hU : ∀ i, IsAffineOpen (U i)) (s : Finset ι) (hs : s.Nonempty) :
    IsAffineOpen (⨅ i ∈ s, U i) := by sorry
