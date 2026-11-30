-- Prove2me | Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isLat_inW_loc
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.isLat_inW_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:58:32.582165+00:00
-- url     : https://prove2.me/theorems/82ac2dce-50d6-545f-8fd7-2dfdceaa0ce5
-- title:
--   Etale Weight Gaps: is Lat in W loc
-- statement:
--   The Etale Weight Gaps construction uses the is Lat in W loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L250-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L250-L253

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.isLat_inW_loc (N : Submodule (𝓞 B.KO) X.Forms) (hN : N ≤ X.Msup ka) (hfg : N.FG)
    (hW : X.locK la (X.Msup ka) ≤ X.locK la N) :
    Formalism.LatticeIndexTer.IsLat (X.Ol la) (X.Kl la) ↥(T0.WL X ka la) (T0.inW X ka la (X.loc la N)) := by sorry
