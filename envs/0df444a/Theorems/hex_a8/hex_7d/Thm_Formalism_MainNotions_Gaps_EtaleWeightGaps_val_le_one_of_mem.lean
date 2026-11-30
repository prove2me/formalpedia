-- Prove2me | Theorems.hex_a8.hex_7d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_val_le_one_of_mem
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.val_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:22.946912+00:00
-- url     : https://prove2.me/theorems/a87d09d1-67cc-5db3-9aaf-77567803cc12
-- title:
--   Etale Weight Gaps: val le one of mem
-- statement:
--   The Etale Weight Gaps construction uses the val le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L60-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L60-L79

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.val_le_one_of_mem {x : X.Kl la}
    (hx : algebraMap (X.Kl la) (Kp X la N) x ∈ Set.range (algebraMap (Op X la N) (Kp X la N))) : Valued.v x ≤ 1 := by sorry
