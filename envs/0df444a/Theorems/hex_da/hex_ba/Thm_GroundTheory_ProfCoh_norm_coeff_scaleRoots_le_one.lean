-- Prove2me | Theorems.hex_da.hex_ba.Thm_GroundTheory_ProfCoh_norm_coeff_scaleRoots_le_one
-- name    : GroundTheory.ProfCoh.norm_coeff_scaleRoots_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:38.928948+00:00
-- url     : https://prove2.me/theorems/dabad99c-cc9d-5849-bbfb-485bddbfaf39
-- title:
--   Prof Coh: norm coeff scale Roots le one
-- statement:
--   The Prof Coh construction uses the norm coeff scale Roots le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L57-L73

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

theorem GroundTheory.ProfCoh.norm_coeff_scaleRoots_le_one {a : L[X]} (ha : a.Monic) {M : ℝ} (hM : 1 ≤ M)
    (haM : ∀ i < a.natDegree, ‖a.coeff i‖ ≤ M) {c : L} (hc : ‖c‖ ≤ M⁻¹) (i : ℕ) :
    ‖(scaleRoots a c).coeff i‖ ≤ 1 := by sorry
