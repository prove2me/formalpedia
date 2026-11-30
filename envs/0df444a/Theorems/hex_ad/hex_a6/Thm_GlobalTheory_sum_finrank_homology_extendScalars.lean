-- Prove2me | Theorems.hex_ad.hex_a6.Thm_GlobalTheory_sum_finrank_homology_extendScalars
-- name    : GlobalTheory.sum_finrank_homology_extendScalars
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:07:04.134667+00:00
-- url     : https://prove2.me/theorems/ada64d22-9b5b-51c6-bcb0-37f8b3641df8
-- title:
--   Global Theory: sum finrank homology extend Scalars
-- statement:
--   The Global Theory construction uses the sum finrank homology extend Scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L520-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L520-L533

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

theorem GlobalTheory.sum_finrank_homology_extendScalars [c.EulerCharSigns]
    (K : HomologicalComplex (ModuleCat.{v} R) c) [∀ i, Module.Finite R (K.X i)]
    (s : Finset ι) (hs : ∀ i ∉ s, IsZero (K.X i)) (k : Type w) [Field k] [Algebra R k] :
    ∑ i ∈ s, (c.χ i : ℤ) * finrank k
      ((((ModuleCat.extendScalars (algebraMap R k)).mapHomologicalComplex c).obj K).homology i) =
    ∑ i ∈ s, (c.χ i : ℤ) * finrank k (k ⊗[R] K.X i) := by sorry
