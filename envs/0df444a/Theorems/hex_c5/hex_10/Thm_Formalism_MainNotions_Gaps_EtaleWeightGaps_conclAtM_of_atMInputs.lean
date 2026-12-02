-- Prove2me | Theorems.hex_c5.hex_10.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_conclAtM_of_atMInputs
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.conclAtM_of_atMInputs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:09:01.167576+00:00
-- url     : https://prove2.me/theorems/c5101958-3ac5-5b9d-a746-cf1c12f8ea73
-- title:
--   Etale Weight Gaps: concl At M of at MInputs
-- statement:
--   The Etale Weight Gaps construction uses the concl At M of at MInputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroOfInputs.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroOfInputs.lean#L47-L69

import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_4c.hex_e7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfInputs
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.conclAtM_of_atMInputs (large₂ : SizeData₂ D) (X : Prov D B P) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR CT : ℝ)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (hH : HypC large₂ (X j h1 h2) H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus)
    (lA : LatAt B j ka) (sA : SupBoundByL2AtWeight large₂ B j ka K.CG K.AG) (mA : LAMwAt large₂ B j ka K.CL K.AL)
    (qA : j < D.R.m → QAt large₂ B j ka K.CRm H.CK Ch Ah Cq Aq T (cc D large₂ C2 A2 CR wL))
    (G : GlobalFamilyData (X j h1 h2) ka wL wF) (Gc PH Prw Pet Pd : ℝ)
    (tW : G.TiedW S Gc Prw) (tTh : G.TiedTh S Gc) (tZ : G.TiedZ S T Gc)
    (tQ : G.TiedQ large₂ S K.CRm T (cc D large₂ C2 A2 CR wL) Ch Ah) (tEt : G.TiedEt large₂ K.Cf K.Af)
    (dH : DeepHerm (X j h1 h2) ka) (dS : DeepSubMul (X j h1 h2)) (dL : DeepLogD (X j h1 h2) ka Pd)
    (pG : PageGd4 (X j h1 h2) ka large₂ K.CG K.AG Pd)
    (sRd : ShareRd (D := D) (j := j) T G.del ((X j h1 h2).rk ka (B.Mlat j ka)))
    (sRho : ShareRhoT (D := D) (j := j) T G.rz G.rq ((X j h1 h2).rk ka (B.Mlat j ka)))
    (sRhoP : ShareRhoP (D := D) (j := j) T G.rq ((X j h1 h2).rk ka (B.Mlat j ka)))
    (hP : PolyDom4 (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka)
    (iZ : ∀ la, InContainZ G la S T) (iM : ∀ la, InContainM G la K.CRm T (cc D large₂ C2 A2 CR wL))
    (hA : D.R.m ≤ j → AtMInputs G S T Gc PH Prw Pet) :
    ConclAtM large₂ (X j h1 h2) S ka wL wF T nus := by sorry
