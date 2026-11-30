-- Prove2me | Theorems.hex_70.hex_12.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_quotSum
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.quotSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:00:14.794497+00:00
-- url     : https://prove2.me/theorems/701235a9-8fc7-522c-b29f-fb38c4e649e2
-- title:
--   Etale Weight Gaps: quot Sum
-- statement:
--   The Etale Weight Gaps construction uses the quot Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L245-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L245-L285

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.quotSum {large₂ : SizeData₂ D} {X : PJ D B P j} {K : KAdm} {H : KHyp} {Ch Ah Cq Aq C2 A2 CR CT : ℝ} {S : Scal B}
    {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ}
    {Gc PH Prw Pet Pd : ℝ} (h1 : 1 ≤ j) (hj : j < D.R.m)
    (h7 : adm7 large₂ B K.CRm H.CK Ch Ah Cq Aq)
    (hH : Hyp large₂ X H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus)
    (G : GlobalFamilyData X ka wL wF)
    (hG : G.Tied large₂ S K.CRm T (cc D large₂ C2 A2 CR wL) Gc Prw Ch Ah K.Cf K.Af)
    (hP : PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka) :
    (∀ la, WeightFamilies.lenAt B la (WeightFamilies.Qm B K.CRm T (cc D large₂ C2 A2 CR wL) j ka ⧸ Submodule.span (𝓞 B.KO)
      (Set.range fun i : Fin G.rq =>
        (Submodule.Quotient.mk (G.th i) : WeightFamilies.Qm B K.CRm T (cc D large₂ C2 A2 CR wL) j ka))) ≠ ⊤) ∧
    Summable (fun la => ((WeightFamilies.lenAt B la (WeightFamilies.Qm B K.CRm T (cc D large₂ C2 A2 CR wL) j ka ⧸ Submodule.span (𝓞 B.KO)
      (Set.range fun i : Fin G.rq =>
        (Submodule.Quotient.mk (G.th i) : WeightFamilies.Qm B K.CRm T (cc D large₂ C2 A2 CR wL) j ka)))).toNat : ℝ) * X.lN la) ∧
    (∑' la, ((WeightFamilies.lenAt B la (WeightFamilies.Qm B K.CRm T (cc D large₂ C2 A2 CR wL) j ka ⧸ Submodule.span (𝓞 B.KO)
      (Set.range fun i : Fin G.rq =>
        (Submodule.Quotient.mk (G.th i) : WeightFamilies.Qm B K.CRm T (cc D large₂ C2 A2 CR wL) j ka)))).toNat : ℝ) * X.lN la) ≤
      2 * (G.rq : ℝ) * WeightFamilies.PPv D large₂ Cq Aq * ka.size := by sorry
