-- Prove2me | Theorems.hex_c9.hex_a9.Thm_GroundTheory_ProfCoh_map_monicOfCoeffs
-- name    : GroundTheory.ProfCoh.map_monicOfCoeffs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:26.176558+00:00
-- url     : https://prove2.me/theorems/c9a92a73-1068-5eb7-85b4-52b031a81467
-- title:
--   Prof Coh: map monic Of Coeffs
-- statement:
--   The Prof Coh construction uses the map monic Of Coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/ApplyCompletionEmbeddingOfLocalDecompHomEqOne.lean#L75-L79

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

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

theorem GroundTheory.ProfCoh.map_monicOfCoeffs {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (c : Fin n → R) :
    (GroundTheory.LocalField.monicOfCoeffs c).map φ = GroundTheory.LocalField.monicOfCoeffs (fun i ↦ φ (c i)) := by sorry
