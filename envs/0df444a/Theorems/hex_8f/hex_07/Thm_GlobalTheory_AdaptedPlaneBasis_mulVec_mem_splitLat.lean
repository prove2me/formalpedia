-- Prove2me | Theorems.hex_8f.hex_07.Thm_GlobalTheory_AdaptedPlaneBasis_mulVec_mem_splitLat
-- name    : GlobalTheory.AdaptedPlaneBasis.mulVec_mem_splitLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:12:09.057302+00:00
-- url     : https://prove2.me/theorems/8f0750e7-0764-5992-be83-dd7d45714fda
-- title:
--   Adapted Plane Basis: mul Vec mem split Lat
-- statement:
--   The Adapted Plane Basis construction uses the mul Vec mem split Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementSplitBasis.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementSplitBasis.lean#L16-L35

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.AdaptedPlaneBasis
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdaptedPlaneBasis.mulVec_mem_splitLat {v : Pl F} (τ : E →ₐ[F] Fv F v) {m k : ℕ} (M : Matrix (Fin m) (Fin k) E)
    {L : Submodule (𝓞 E) (Fin k → E)} {L' : Submodule (𝓞 E) (Fin m → E)} (hM : ∀ x ∈ L, M *ᵥ x ∈ L')
    {u : Fin k → Fv F v} (hu : u ∈ splitLat τ L) : M.map τ *ᵥ u ∈ splitLat τ L' := by sorry
