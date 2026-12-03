-- Prove2me | Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
-- name    : GlobalTheory.coh.disjointEquiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:29.021727+00:00
-- url     : https://prove2.me/theorems/72b0f8a3-f310-5c45-bc6c-d43060a82c45
-- title:
--   coh: disjoint Equiv apply
-- statement:
--   The coh construction uses the disjoint Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L322-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L322-L324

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
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] {κ : Type w}
  {V : X.Opens} {U : κ → X.Opens}

theorem GlobalTheory.coh.disjointEquiv_apply (hc : ⨆ i, U i = ⊤)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (F : X.Modules) (n : ℕ) (x : coh F n) (i : κ) :
    coh.disjointEquiv R hc hd F n x i = cohOn.res R F le_top n x := by sorry

attribute [defeq] GlobalTheory.coh.disjointEquiv_apply
