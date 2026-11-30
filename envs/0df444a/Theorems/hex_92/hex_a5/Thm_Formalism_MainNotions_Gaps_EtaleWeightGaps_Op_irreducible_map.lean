-- Prove2me | Theorems.hex_92.hex_a5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_irreducible_map
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Op.irreducible_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:59:08.927347+00:00
-- url     : https://prove2.me/theorems/92a5c3de-4960-499f-b4c9-feade92688ba
-- title:
--   Op: irreducible map
-- statement:
--   The Op construction uses the irreducible map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AlgebraMapOlInjective.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AlgebraMapOlInjective.lean#L50-L53

import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SUnitsEulerDifference
import Definitions.hex_40.hex_37.Def_Formalism_GaussIdealIdentity_GaussIdealPrimality_GaussLocalizationLengthHolds
import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Op.irreducible_map {ϖ : X.Ol la} (h : Irreducible ϖ) :
    Irreducible (algebraMap (X.Ol la) (Op X la N) ϖ) := by sorry
