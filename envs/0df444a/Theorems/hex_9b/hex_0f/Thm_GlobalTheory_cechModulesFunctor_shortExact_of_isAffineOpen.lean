-- Prove2me | Theorems.hex_9b.hex_0f.Thm_GlobalTheory_cechModulesFunctor_shortExact_of_isAffineOpen
-- name    : GlobalTheory.cechModulesFunctor_shortExact_of_isAffineOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:31.841544+00:00
-- url     : https://prove2.me/theorems/9b0fa8f0-9f86-50ae-9b69-99c914bc1471
-- title:
--   Global Theory: cech Modules Functor short Exact of is Affine Open
-- statement:
--   The Global Theory construction uses the cech Modules Functor short Exact of is Affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L79-L82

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
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [LinearOrder ι] [Finite ι]
  (hc : ⨆ i, U i = ⊤) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i))
omit [Finite ι]
include hU

theorem GlobalTheory.cechModulesFunctor_shortExact_of_isAffineOpen {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] :
    (S.map (cechModulesFunctor R ⊤ U)).ShortExact := by sorry
