-- Prove2me | Theorems.hex_55.hex_95.Thm_GlobalTheory_cechHEquivCoh_map
-- name    : GlobalTheory.cechHEquivCoh_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:15.841623+00:00
-- url     : https://prove2.me/theorems/5595555e-b8cb-5217-877f-e99645a14e6f
-- title:
--   Global Theory: cech HEquiv Coh map
-- statement:
--   The Global Theory construction uses the cech HEquiv Coh map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L65-L69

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

theorem GlobalTheory.cechHEquivCoh_map {F G : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G)
    (n : ℕ) (x : cechH R F ⊤ U n) :
    cechHEquivCoh R hc hU G n ((cechHMap R ⊤ U φ n).hom x) =
      cohOn.map R φ ⊤ n (cechHEquivCoh R hc hU F n x) := by sorry
