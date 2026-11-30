-- Prove2me | Theorems.hex_b9.hex_ff.Thm_GlobalTheory_AdjDescent_jm_conjTranspose
-- name    : GlobalTheory.AdjDescent.jm_conjTranspose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:10:33.0295+00:00
-- url     : https://prove2.me/theorems/b9ff5d43-0812-5d73-bd53-f1f283efbed3
-- title:
--   Adj Descent: jm conj Transpose
-- statement:
--   The Adj Descent construction uses the jm conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointIntertwinerDiscreteSeriesDescends.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointIntertwinerDiscreteSeriesDescends.lean#L16-L18

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open Matrix
open GlobalTheory GlobalTheory.AdjDescent

theorem GlobalTheory.AdjDescent.jm_conjTranspose (p q : ℕ) : (Jm p q)ᴴ = Jm p q := by sorry
