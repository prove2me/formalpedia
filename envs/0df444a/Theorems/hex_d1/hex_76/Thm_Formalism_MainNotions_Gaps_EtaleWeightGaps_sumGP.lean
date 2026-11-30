-- Prove2me | Theorems.hex_d1.hex_76.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_sumGP
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.sumGP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:38:38.978483+00:00
-- url     : https://prove2.me/theorems/d176bda9-dae9-5d4e-826a-e79fef849c4a
-- title:
--   Etale Weight Gaps: sum GP
-- statement:
--   The Etale Weight Gaps construction uses the sum GP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PvsDimYPos.lean#L164-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PvsDimYPos.lean#L164-L278

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4b.hex_f2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QuotientParamNonneg
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.sumGP (large₂ : SizeData₂ D) (X : PJ D B P j) (h1 : 1 ≤ j) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR : ℝ)
    {ka wL wF : WeightFamilies.Wt D j} (T nP nW : ℕ) (h0 : ℝ)
    (hA : ParA large₂ H.CA) (hS : SetC large₂ X H.CK H.C1 H.A1 ka wL wF T nP nW h0) (h3 : H3 large₂ H C2 A2 CR 0 wL T)
    (h4 : H4 large₂ X H C2 A2 CR ka wL wF T nW)
    (G : GlobalFamilyData X ka wL wF) (Gc PH Prw Pet Pd : ℝ)
    (hth' : ∀ i, WeightFamilies.meanLogSup B (G.th' i) ≤ Gc * wF.size)
    (hlogd : Real.log (finrank B.KO (B.Cusp j ka) : ℝ) ≤ Pd)
    (hRδ : (Nat.choose (T - 1) (WeightFamilies.dimY D j) : ℝ) * G.del ≤ (X.rk ka (B.Mlat j ka) : ℕ))
    (hSh1 : (G.rz : ℝ) ≤ 22 * (WeightFamilies.dimY D j : ℝ) ^ 2 * (X.rk ka (B.Mlat j ka) : ℕ) / T)
    (hSh2 : (G.rq : ℝ) ≤ 22 * (WeightFamilies.dimY D j : ℝ) ^ 2 * (X.rk ka (B.Mlat j ka) : ℕ) / T)
    (hP : PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka)
    (Qf : ∀ la, LocalPointData G la) (hHt : Heights Qf Gc PH Prw Pet) :
    (Nat.choose (T - 1) (WeightFamilies.dimY D j) : ℝ) * ((∑' la, ((Qf la).Ila.toNat : ℝ) * X.lN la) +
        (if j < D.R.m then (T : ℝ) * (max 0 (cc D large₂ C2 A2 CR wL) / (2 * (G.iet : ℝ))) *
          ∑' la, (Qf la).Net * X.lN la else 0)) +
      G.rz * ((2 * Gc + Prw + WeightFamilies.PP0v D large₂ K.CL K.AL * (1 + Real.log ka.size) + 3 / 2 * (Pd + PO D large₂)) * ka.size) +
      2 * (G.rq : ℝ) * WeightFamilies.PPv D large₂ Cq Aq * ka.size ≤
      X.rk ka (B.Mlat j ka) * D.R.f * D.R.m * large₂.sc.b * large₂.de2 := by sorry
