-- Prove2me | Theorems.hex_b1.hex_60.Thm_PoleLengthBounds_THs_ym_mem
-- name    : PoleLengthBounds.THs.ym_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:09:13.195583+00:00
-- url     : https://prove2.me/theorems/b160ae2b-bd05-5148-a9e9-3d9f33a351a5
-- title:
--   THs: ym mem
-- statement:
--   The THs construction uses the ym mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/TaylorHasse.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/TaylorHasse.lean#L73-L77

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
open PoleLengthBounds.THs
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))

theorem PoleLengthBounds.THs.ym_mem (γ : Fin (WeightFamilies.dimY D j) → ℕ) :
    ((ym G la γ : ↥(Frac0 X la G.w)) : Lw X la G.w) ∈ Jid X la G.w ^ (∑ i, γ i) • HK X la G.w (wt0 D j) := by sorry
