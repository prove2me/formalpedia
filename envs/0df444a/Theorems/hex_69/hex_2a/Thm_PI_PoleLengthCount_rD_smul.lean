-- Prove2me | Theorems.hex_69.hex_2a.Thm_PI_PoleLengthCount_rD_smul
-- name    : PI.PoleLengthCount.rD_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:45:31.5555+00:00
-- url     : https://prove2.me/theorems/692a0977-653a-5c50-b53a-0d379134d5cd
-- title:
--   Pole Length Count: r D smul
-- statement:
--   The Pole Length Count construction uses the r D smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LeOrdASmulOsK.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LeOrdASmulOsK.lean#L55-L69

import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))

theorem PI.PoleLengthCount.rD_smul (β : Idx D j G.N →₀ ℕ) (r : Op X la G.N) (x : ↥(HK X la G.w wF)) :
    rD G la β (algebraMap (Op X la G.N) (Kp X la G.N) r • x) =
      ∑ q ∈ antidiagonal β, hasseOp X la G.N q.1 r • rD G la q.2 x := by sorry
