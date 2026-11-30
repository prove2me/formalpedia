-- Prove2me | Theorems.hex_ba.hex_0e.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_deepSt_apply
-- name    : Formalism.MainNotions.Gaps.FamilyHypotheses.deepSt_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:00:42.683126+00:00
-- url     : https://prove2.me/theorems/ba0e8f8b-08c1-5ebc-9a2a-4ebf50be275c
-- title:
--   Family Hypotheses: deep St apply
-- statement:
--   The Family Hypotheses construction uses the deep St apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L302-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L302-L308

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (F : ShimFam D G Lev) (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) (iW : ℕ → I)
  (hiW : ∀ j, 1 ≤ j → j < D.R.m → dat (iW j) = datW D F.κg j)

theorem Formalism.MainNotions.Gaps.FamilyHypotheses.deepSt_apply {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR CT CG AG : ℝ} {Pd : (j : ℕ) → WeightFamilies.Wt D j → ℝ}
    (h : DeepSt F I dat hI iW hiW large₂ H C2 A2 CR CT CG AG Pd)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal (toWeightFamilies F)) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
    (nus : HeightOneSpectrum (𝓞 (toWeightFamilies F).KO) → ℝ)
    (hH : Hyp large₂ (toWeightAlgebra F I dat hI iW hiW j h1 h2) H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.DeepIn (toWeightAlgebra F I dat hI iW hiW j h1 h2) ka large₂ CG AG (Pd j ka) := by sorry
