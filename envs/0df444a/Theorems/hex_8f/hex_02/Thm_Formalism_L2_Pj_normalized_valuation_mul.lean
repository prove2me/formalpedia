-- Prove2me | Theorems.hex_8f.hex_02.Thm_Formalism_L2_Pj_normalized_valuation_mul
-- name    : Formalism.L2.Pj.normalized_valuation_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:25.739689+00:00
-- url     : https://prove2.me/theorems/8f023151-ff1c-5e54-b762-0c54d3c2bcfe
-- title:
--   Pj: normalized valuation mul
-- statement:
--   The Pj construction uses the normalized valuation mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormalizedValuationMul.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormalizedValuationMul.lean#L110-L114

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}

theorem Formalism.L2.Pj.normalized_valuation_mul {T : CDVR} {e : ℕ} (he : 0 < e) (b : T.Fr) (hb : b ≠ 0) :
    (e : ℝ) * (nval T.V e b).toReal = (vV T.V b : ℝ) := by sorry
