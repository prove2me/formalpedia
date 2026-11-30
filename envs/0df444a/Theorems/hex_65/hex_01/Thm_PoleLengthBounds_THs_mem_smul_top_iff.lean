-- Prove2me | Theorems.hex_65.hex_01.Thm_PoleLengthBounds_THs_mem_smul_top_iff
-- name    : PoleLengthBounds.THs.mem_smul_top_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:31.293129+00:00
-- url     : https://prove2.me/theorems/650108d5-2dd1-5b34-b636-0d18f22c6c5e
-- title:
--   THs: mem smul top iff
-- statement:
--   The THs construction uses the mem smul top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/TaylorHasse.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/TaylorHasse.lean#L20-L27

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

theorem PoleLengthBounds.THs.mem_smul_top_iff (u : WeightFamilies.Wt D j) (a : ℕ) (x : ↥(HK X la G.w u)) :
    x ∈ Jid X la G.w ^ a • (⊤ : Submodule ↥(Frac0 X la G.w) ↥(HK X la G.w u)) ↔
      (x : Lw X la G.w) ∈ Jid X la G.w ^ a • HK X la G.w u := by sorry
