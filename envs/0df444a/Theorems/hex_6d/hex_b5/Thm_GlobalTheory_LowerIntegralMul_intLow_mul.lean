-- Prove2me | Theorems.hex_6d.hex_b5.Thm_GlobalTheory_LowerIntegralMul_intLow_mul
-- name    : GlobalTheory.LowerIntegralMul.intLow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:14:52.330519+00:00
-- url     : https://prove2.me/theorems/6db535cf-26d8-5abc-a578-c86ac20552b8
-- title:
--   Lower Integral Mul: int Low mul
-- statement:
--   The Lower Integral Mul construction uses the int Low mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntLowMul.lean#L5-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntLowMul.lean#L5-L28

import Definitions.hex_09.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolCut
import Definitions.hex_34.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntLowMul
import Theorems.hex_a7.hex_4b.Thm_Formalism_L2_SG_Pf_PCount_intLow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LowerIntegralMul

theorem GlobalTheory.LowerIntegralMul.intLow_mul {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
    [TopologicalSpace E] [MeasurableSpace E] (Mp : Formalism.MainNotions.S.Loc.Model F E) {n : ℕ}
    {l l' : Matrix (Fin n) (Fin n) E} (hl : Formalism.MainNotions.S.TieN.IntLow Mp l) (hl' : Formalism.MainNotions.S.TieN.IntLow Mp l') :
    Formalism.MainNotions.S.TieN.IntLow Mp (l * l') := by sorry
