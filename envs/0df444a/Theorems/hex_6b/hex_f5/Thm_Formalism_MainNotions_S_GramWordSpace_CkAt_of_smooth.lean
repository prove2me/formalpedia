-- Prove2me | Theorems.hex_6b.hex_f5.Thm_Formalism_MainNotions_S_GramWordSpace_CkAt_of_smooth
-- name    : Formalism.MainNotions.S.GramWordSpace.CkAt.of_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:54.817763+00:00
-- url     : https://prove2.me/theorems/6bf5ac7b-fc7f-5411-8b04-71998f31fd51
-- title:
--   Ck At: of smooth
-- statement:
--   The Ck At construction uses the of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FamilyBlockLiftEstimate.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FamilyBlockLiftEstimate.lean#L82-L85

import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_63.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsGramNorm
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology NumberField
open scoped ContDiff ComplexOrder nonZeroDivisors
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.GramWordSpace
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.MainNotions.S.GramWordSpace.CkAt.of_smooth {Lt : Lev} {F : Lt.GF} (h : SmoothOnH (Hpk (Lt.k0 + 1) Lt.r) F) (o : ℕ) {g₀ : Mat Lt.k0 Lt.r}
    (hg : g₀ ∈ UH (Hpk (Lt.k0 + 1) Lt.r)) : CkAt Lt o F g₀ := by sorry
