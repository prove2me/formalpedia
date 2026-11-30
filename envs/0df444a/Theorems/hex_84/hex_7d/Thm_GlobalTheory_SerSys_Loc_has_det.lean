-- Prove2me | Theorems.hex_84.hex_7d.Thm_GlobalTheory_SerSys_Loc_has_det
-- name    : GlobalTheory.SerSys.Loc.has_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:10:59.445646+00:00
-- url     : https://prove2.me/theorems/847d1a92-3e7c-5220-9248-00a816b4f825
-- title:
--   Loc: has det
-- statement:
--   The Loc construction uses the has det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DetCharacterMemPrincipalCongruenceFixedVectors.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DetCharacterMemPrincipalCongruenceFixedVectors.lean#L215-L218

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
attribute [local instance] GlobalTheory.SerSys.factTypePrime
open GlobalTheory.SerSys.Loc
open Matrix.GeneralLinearGroup
variable {μ : ℚ_[g]ˣ →* ℂˣ} {χ : (ZMod g)ˣ →* ℂˣ} (h : TamePart μ χ) {n : ℕ}
include h

theorem GlobalTheory.SerSys.Loc.has_det (S : Sys g) (f : (ZMod g)[X]) : Has S (Model.detRep n μ) f ↔ CharIn S χ n f := by sorry
