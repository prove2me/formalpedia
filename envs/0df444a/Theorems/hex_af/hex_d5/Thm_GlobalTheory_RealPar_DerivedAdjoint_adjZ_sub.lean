-- Prove2me | Theorems.hex_af.hex_d5.Thm_GlobalTheory_RealPar_DerivedAdjoint_adjZ_sub
-- name    : GlobalTheory.RealPar.DerivedAdjoint.adjZ_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:10:23.813371+00:00
-- url     : https://prove2.me/theorems/afd57baa-95f4-5eaa-9285-a707f01ffe40
-- title:
--   Derived Adjoint: adj Z sub
-- statement:
--   The Derived Adjoint construction uses the adj Z sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L40-L42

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

theorem GlobalTheory.RealPar.DerivedAdjoint.adjZ_sub (X Y : Mat p q) : adjZ (X - Y) = adjZ X - adjZ Y := by sorry
