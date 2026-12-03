-- Prove2me | Theorems.hex_d2.hex_65.Thm_GlobalTheory_exists_fin_affine_cover
-- name    : GlobalTheory.exists_fin_affine_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:30:09.910485+00:00
-- url     : https://prove2.me/theorems/d2652b75-b824-59ea-8909-707f717aa71f
-- title:
--   Global Theory: exists fin affine cover
-- statement:
--   The Global Theory construction uses the exists fin affine cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L39-L43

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

theorem GlobalTheory.exists_fin_affine_cover (hV : IsCompact (V : Set X)) :
    ∃ (m : ℕ) (U : Fin m → X.Opens), (∀ i, IsAffineOpen (U i)) ∧ ⨆ i, U i = V := by sorry
