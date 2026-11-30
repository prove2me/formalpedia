-- Prove2me | Theorems.hex_74.hex_58.Thm_P2M_PoleLengthBounds_THs_smul_eq_mul__11ddbd34b006
-- name    : P2M_PoleLengthBounds_THs_smul_eq_mul__11ddbd34b006
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:33:26.249606+00:00
-- url     : https://prove2.me/theorems/74586208-cc12-50e9-bb3d-65aaea23c7b5
-- title:
--   P2 M Pole Length Bounds THs smul eq mul  11ddbd34b006: P2 M Pole Length Bounds THs smul eq mul  11ddbd34b006
-- statement:
--   The P2 M Pole Length Bounds THs smul eq mul  11ddbd34b006 construction uses the P2 M Pole Length Bounds THs smul eq mul  11ddbd34b006 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/TaylorHasse.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/TaylorHasse.lean#L29-L29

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

theorem P2M_PoleLengthBounds_THs_smul_eq_mul__11ddbd34b006 (f : ↥(Frac0 X la G.w)) (z : Lw X la G.w) : f • z = (f : Lw X la G.w) * z := by sorry

alias «PoleLengthBounds».«THs».«smul_eq_mul'» := P2M_PoleLengthBounds_THs_smul_eq_mul__11ddbd34b006
