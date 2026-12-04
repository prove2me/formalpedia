-- Prove2me | Theorems.hex_68.hex_23.Thm_GroundTheory_ProfCoh_exists_adjoin_eq_of_dense
-- name    : GroundTheory.ProfCoh.exists_adjoin_eq_of_dense
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:37.643767+00:00
-- url     : https://prove2.me/theorems/682339d3-214a-5b1c-9c9a-3d433c98564e
-- title:
--   Prof Coh: exists adjoin eq of dense
-- statement:
--   The Prof Coh construction uses the exists adjoin eq of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L81-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L81-L126

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable {L : Type*} [NormedField L]

theorem GroundTheory.ProfCoh.exists_adjoin_eq_of_dense {k L : Type*} [Field k] [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] [Algebra k L] (hk : DenseRange (algebraMap k L)) {f : L[X]}
    (hfm : f.Monic) (hirr : Irreducible f) (hsep : f.Separable) (hfc : ∀ i, ‖f.coeff i‖ ≤ 1)
    (hpos : 0 < f.natDegree) (Ω : Type*) [Field Ω] [Algebra L Ω] [Algebra k Ω]
    [IsScalarTower k L Ω] [IsAlgClosed Ω] :
    ∃ g₀ : k[X], g₀.Monic ∧ ∃ β : Ω, aeval β g₀ = 0 ∧ ∃ α' : Ω, aeval α' f = 0 ∧
      IntermediateField.adjoin L {α'} = IntermediateField.adjoin L {β} := by sorry
