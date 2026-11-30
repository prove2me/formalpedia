-- Prove2me | Theorems.hex_b4.hex_cc.Thm_GlobalTheory_InducedPBW_Equivariant_pLin_unitP
-- name    : GlobalTheory.InducedPBW.Equivariant.pLin_unitP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:46:11.192749+00:00
-- url     : https://prove2.me/theorems/b4cc3c8f-b275-57a1-bb7e-8891b58adfa5
-- title:
--   Equivariant: p Lin unit P
-- statement:
--   The Equivariant construction uses the p Lin unit P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L18-L27

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Equivariant
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ}

theorem GlobalTheory.InducedPBW.Equivariant.pLin_unitP (ab : PIx p q) : pLin (unitP ab) = MvPolynomial.X ab := by sorry
