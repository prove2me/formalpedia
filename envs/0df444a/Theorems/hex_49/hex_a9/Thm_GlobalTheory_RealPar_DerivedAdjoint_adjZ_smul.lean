-- Prove2me | Theorems.hex_49.hex_a9.Thm_GlobalTheory_RealPar_DerivedAdjoint_adjZ_smul
-- name    : GlobalTheory.RealPar.DerivedAdjoint.adjZ_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:10:44.096635+00:00
-- url     : https://prove2.me/theorems/49a912db-951c-50e0-8ebe-fb142491b406
-- title:
--   Derived Adjoint: adj Z smul
-- statement:
--   The Derived Adjoint construction uses the adj Z smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L44-L46

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.DerivedAdjoint
variable {p q : ℕ}

theorem GlobalTheory.RealPar.DerivedAdjoint.adjZ_smul (c : ℂ) (X : Mat p q) : adjZ (c • X) = star c • adjZ X := by sorry
