-- Prove2me | Theorems.hex_74.hex_f0.Thm_Spinor_coe_cliffordInvertibleVectorNormUnit
-- name    : Spinor.coe_cliffordInvertibleVectorNormUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:37.493807+00:00
-- url     : https://prove2.me/theorems/74f08d5b-c182-5f08-af77-6bf9396ca311
-- title:
--   Spinor: coe clifford Invertible Vector Norm Unit
-- statement:
--   The Spinor construction uses the coe clifford Invertible Vector Norm Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L147-L150
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L147-L150

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.coe_cliffordInvertibleVectorNormUnit (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) :
    (cliffordInvertibleVectorNormUnit Q m : R) = -Q m.1 := by sorry
