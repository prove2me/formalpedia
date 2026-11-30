-- Prove2me | Theorems.hex_9d.hex_c2.Thm_Formalism_MainNotions_BridgeLemma_full_statement_of_parts
-- name    : Formalism.MainNotions.BridgeLemma.full_statement_of_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:32.554492+00:00
-- url     : https://prove2.me/theorems/9dc23f38-c175-579c-8f8d-483ea1d86623
-- title:
--   Bridge Lemma: full statement of parts
-- statement:
--   The Bridge Lemma construction uses the full statement of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L962-L971
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L962-L971

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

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

theorem Formalism.MainNotions.BridgeLemma.full_statement_of_parts (D : Formalism.BasicNotions.D7) (Cres : ℝ) (n₀ : ℕ) (A Cb C c cb : ℝ) (i0 : HarishChandraFormulaStatement D) (i1 : IntegralityFromMetric D)
    (i2 : IntegrabilityFromDecay D) (i3 : AbstractGroupProjectorForDatum D) (i4 : LocalProjectorFromSchur D) (i5 : HodgeTateFromSandwich D n₀ A Cb)
    (i6 : TowerRallisLemma D Cres n₀ A Cb C c cb) : Stmt D Cres n₀ A Cb C c cb := by sorry
