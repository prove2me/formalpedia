-- Prove2me | Theorems.hex_d1.hex_80.Thm_Formalism_MainNotions_BridgeLemma_decay_exponent_monotone
-- name    : Formalism.MainNotions.BridgeLemma.decay_exponent_monotone
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:16:47.294376+00:00
-- url     : https://prove2.me/theorems/d1801028-bf4b-4e0a-9f12-7a0797cb0c1e
-- title:
--   Bridge Lemma: decay exponent monotone
-- statement:
--   The Bridge Lemma construction uses the decay exponent monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L510-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L510-L516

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

theorem Formalism.MainNotions.BridgeLemma.decay_exponent_monotone {h : ℝ} (hh : 0 ≤ h) (q : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Formalism.HermitianLatticeCounting.S7.decExp h q s ≤ Formalism.HermitianLatticeCounting.S7.decExp h q t := by sorry
