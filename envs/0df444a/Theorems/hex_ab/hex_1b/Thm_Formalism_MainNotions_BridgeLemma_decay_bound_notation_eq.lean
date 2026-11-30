-- Prove2me | Theorems.hex_ab.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_decay_bound_notation_eq
-- name    : Formalism.MainNotions.BridgeLemma.decay_bound_notation_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:54:34.977962+00:00
-- url     : https://prove2.me/theorems/ab1b506f-1ba7-56d8-9ba3-c11886f21248
-- title:
--   Bridge Lemma: decay bound notation eq
-- statement:
--   The Bridge Lemma construction uses the decay bound notation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L503-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L503-L508

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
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

theorem Formalism.MainNotions.BridgeLemma.decay_bound_notation_eq {n : ℕ} (q : ℕ) (h : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    decBound q h Y = Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp h q (Real.sqrt (Formalism.REAL.hs Y)))) := by sorry
