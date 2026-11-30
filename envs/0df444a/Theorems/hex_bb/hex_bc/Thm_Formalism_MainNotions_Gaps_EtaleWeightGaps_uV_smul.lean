-- Prove2me | Theorems.hex_bb.hex_bc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_uV_smul
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.uV_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:19.178505+00:00
-- url     : https://prove2.me/theorems/bbbc0197-5428-5cb4-aaf9-2e5e4710ef9a
-- title:
--   Etale Weight Gaps: u V smul
-- statement:
--   The Etale Weight Gaps construction uses the u V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L190-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IteratedWeightAtVanishingOrder.lean#L190-L194

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) (ka : WeightFamilies.Wt D j)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.uV_smul (a : B.KO) (F : B.Cusp j ka) :
    uV X la N ka (a • F) = jF X la N (MvPolynomial.C a) • uV X la N ka F := by sorry
