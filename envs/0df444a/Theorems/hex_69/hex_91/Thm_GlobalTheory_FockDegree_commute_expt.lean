-- Prove2me | Theorems.hex_69.hex_91.Thm_GlobalTheory_FockDegree_commute_expt
-- name    : GlobalTheory.FockDegree.commute_expt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:23:05.66515+00:00
-- url     : https://prove2.me/theorems/6991e6aa-0f81-59a0-bccc-ca873234b90d
-- title:
--   Fock Degree: commute expt
-- statement:
--   The Fock Degree construction uses the commute expt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L72-L79

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDegree
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg

theorem GlobalTheory.FockDegree.commute_expt {p q : ℕ} (T : GrpData p q) (k : T.G) (hk : k ∈ T.Kset) (t : ℝ) :
    k * T.expt (t • (Complex.I • Jm p q)) = T.expt (t • (Complex.I • Jm p q)) * k := by sorry
