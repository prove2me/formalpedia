-- Prove2me | Theorems.hex_76.hex_68.Thm_GlobalTheory_CharpolyIso_cp_asModule
-- name    : GlobalTheory.CharpolyIso.cp_asModule
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:56.168437+00:00
-- url     : https://prove2.me/theorems/766844c5-8ea2-554d-9350-615464ee5679
-- title:
--   Charpoly Iso: cp as Module
-- statement:
--   The Charpoly Iso construction uses the cp as Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittExistsEquivOfCharpolyEqHypotheses.lean#L136-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittExistsEquivOfCharpolyEqHypotheses.lean#L136-L143

import Mathlib
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharpolyIso
open Module Polynomial GlobalTheory.TraceIso
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

theorem GlobalTheory.CharpolyIso.cp_asModule {Γ V : Type} [Monoid Γ] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k Γ V) (a : MonoidAlgebra k Γ) :
    haveI : FiniteDimensional k ρ.asModule := ρ.asModuleEquiv.symm.finiteDimensional
    cp k ρ.asModule a = LinearMap.charpoly (ρ.asAlgebraHom a) := by sorry
