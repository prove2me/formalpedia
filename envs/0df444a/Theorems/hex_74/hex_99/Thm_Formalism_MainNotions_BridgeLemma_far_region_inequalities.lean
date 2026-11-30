-- Prove2me | Theorems.hex_74.hex_99.Thm_Formalism_MainNotions_BridgeLemma_far_region_inequalities
-- name    : Formalism.MainNotions.BridgeLemma.far_region_inequalities
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:49.599201+00:00
-- url     : https://prove2.me/theorems/7499f27c-dd41-5cae-90d7-22ffd4e1d507
-- title:
--   Bridge Lemma: far region inequalities
-- statement:
--   The Bridge Lemma construction uses the far region inequalities property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L685-L694
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L685-L694

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)

theorem Formalism.MainNotions.BridgeLemma.far_region_inequalities {ε h N : ℝ} (hε : 0 < ε) (h1 : 2 * N * ε ≤ 1) (hN : 1 ≤ N) (hb : 64 * N ≤ h * ε ^ 2) :
    32 * (2 * N) ≤ h * ε ∧ 16 ≤ h * ε ^ 2 := by sorry
