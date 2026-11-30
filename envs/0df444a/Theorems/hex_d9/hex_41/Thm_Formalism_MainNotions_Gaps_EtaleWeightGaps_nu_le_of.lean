-- Prove2me | Theorems.hex_d9.hex_41.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_nu_le_of
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.nu_le_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:04:07.946261+00:00
-- url     : https://prove2.me/theorems/d941de6e-0201-4876-9f4b-75b501786530
-- title:
--   Etale Weight Gaps: nu le of
-- statement:
--   The Etale Weight Gaps construction uses the nu le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/VEtNonnegOfTied.lean#L45-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/VEtNonnegOfTied.lean#L45-L60

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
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
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.nu_le_of {large₂ : SizeData₂ D} {H : KHyp} {S : Scal B} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ}
    (hH1 : H1 large₂ X H S wL nus) (Q : LocalPointData G la) (ζ : PtsG G la) (c : ℝ) (hc : cc D large₂ H.Cc H.Ac H.CRc wL ≤ c)
    (hd1 : X.depth S.sW wL la (Q.y ζ) ≠ ⊤) (hd2 : X.depth S.sW wL la (Q.y ζ) ≠ ⊥)
    (hfin : j < D.R.m → X.vAt la (Q.y ζ) (X.inc _ G.et) ≠ ⊤)
    (hEt : j < D.R.m → 0 < G.iet ∧
      ∀ y : X.Pt la, ((2 * G.iet * X.phiC la y : ℝ) : EReal) ≤ X.vAt la y (X.inc _ G.et)) :
    Q.nu S ζ ≤ nus la + max 0 c * vEt Q ζ := by sorry
