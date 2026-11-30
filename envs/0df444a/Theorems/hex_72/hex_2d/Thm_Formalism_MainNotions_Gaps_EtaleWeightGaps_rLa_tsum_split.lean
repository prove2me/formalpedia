-- Prove2me | Theorems.hex_72.hex_2d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rLa_tsum_split
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.rLa_tsum_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:59:46.742156+00:00
-- url     : https://prove2.me/theorems/722d8975-08fe-5087-8429-eaae2fe79a00
-- title:
--   Etale Weight Gaps: r La tsum split
-- statement:
--   The Etale Weight Gaps construction uses the r La tsum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LenAtEqZeroOfSubsingleton.lean#L152-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LenAtEqZeroOfSubsingleton.lean#L152-L192

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.rLa_tsum_split {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF}
    (Qf : ∀ la, LocalPointData G la) (CRm : ℝ) (T : ℕ) (c : ℝ)
    (hI : Summable (fun la => ((Qf la).Ila.toNat : ℝ) * X.lN la))
    (hN : j < D.R.m → Summable (fun la => (Qf la).Net * X.lN la))
    (hC : Summable (fun la => (Formalism.MainNotions.Gaps.SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * X.lN la))
    (hQ : Summable (fun la => lenQ G CRm T c la * X.lN la)) :
    Summable (fun la => rLa (Qf la) CRm T c * X.lN la) ∧
    ∑' la, rLa (Qf la) CRm T c * X.lN la =
      (Nat.choose (T - 1) (WeightFamilies.dimY D j) : ℝ) * ((∑' la, ((Qf la).Ila.toNat : ℝ) * X.lN la) +
        (if j < D.R.m then (T : ℝ) * (max 0 c / (2 * (G.iet : ℝ))) * ∑' la, (Qf la).Net * X.lN la else 0)) +
      (∑' la, (Formalism.MainNotions.Gaps.SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * X.lN la) +
      ∑' la, lenQ G CRm T c la * X.lN la := by sorry
