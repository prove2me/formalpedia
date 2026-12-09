-- Prove2me | Theorems.hex_cb.hex_16.Thm_GlobalTheory_FlagModulus_map_conj_smallerUnitary_flagUnipotent_haar
-- name    : GlobalTheory.FlagModulus.map_conj_smallerUnitary_flagUnipotent_haar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T04:02:39.47626+00:00
-- url     : https://prove2.me/theorems/cb16beb2-4aa1-5695-a229-f6992f0b86a1
-- title:
--   Flag Modulus: map conj smaller Unitary flag Unipotent haar
-- statement:
--   The Flag Modulus construction uses the map conj smaller Unitary flag Unipotent haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MapConjSmallerUnitaryFlagUnipotentHaar.lean#L24-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MapConjSmallerUnitaryFlagUnipotentHaar.lean#L24-L55

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapMulMtEq
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarCoords
import Definitions.hex_38.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapConjSmallerUnitaryFlagUnipotentHaar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}

theorem GlobalTheory.FlagModulus.map_conj_smallerUnitary_flagUnipotent_haar : ∀ (D : D7) (S S₀ : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ) (ν : Measure (flagN d)),
    ν.IsHaarMeasure → ∀ h : GA D S₀,
      ν.map (fun n : flagN d => d.emb0 h * n.1 * (d.emb0 h)⁻¹) = ν.map Subtype.val := by sorry
