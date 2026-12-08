-- Prove2me | Theorems.hex_87.hex_0f.Thm_GlobalTheory_FlagModulus_wittHyperbolic_conj_smallerGroup_coords
-- name    : GlobalTheory.FlagModulus.wittHyperbolic_conj_smallerGroup_coords
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T04:23:38.909305+00:00
-- url     : https://prove2.me/theorems/870fceb8-38c6-585f-9ad7-ad7199510731
-- title:
--   Flag Modulus: witt Hyperbolic conj smaller Group coords
-- statement:
--   The Flag Modulus construction uses the witt Hyperbolic conj smaller Group coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MapConjSmallerUnitaryFlagUnipotentHaar.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MapConjSmallerUnitaryFlagUnipotentHaar.lean#L16-L22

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

theorem GlobalTheory.FlagModulus.wittHyperbolic_conj_smallerGroup_coords (d : HypDec S S₀ ρ) (h : GA D S₀) (u : GL (Fin ρ) (AE D)) (b : Mx D ρ S₀.rank)
    (c : skewA D ρ) : d.emb0 h * (d.levi u * (d.nB b * d.nC c)) * (d.emb0 h)⁻¹ =
      d.levi u * (d.nB (b ⬝ mt S₀ h⁻¹) * d.nC c) := by sorry
