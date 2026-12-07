-- Prove2me | Theorems.hex_76.hex_60.Thm_PositivityTheory_Groth_GrothendieckClassGeneralLinear_class_gl_eq_class
-- name    : PositivityTheory.Groth.GrothendieckClassGeneralLinear.class_gl_eq_class
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:03:11.618522+00:00
-- url     : https://prove2.me/theorems/76602990-e3b4-59a2-9cec-f40e347927c0
-- title:
--   Grothendieck Class General Linear: class gl eq class
-- statement:
--   The Grothendieck Class General Linear construction uses the class gl eq class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassGlEqClass.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassGlEqClass.lean#L12-L15

import Mathlib
import Definitions.hex_38.hex_35.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_PhiZBijective
import Definitions.hex_01.hex_e3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassGlEqClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth

theorem PositivityTheory.Groth.GrothendieckClassGeneralLinear.class_gl_eq_class {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (h : HasFiniteLength π) :
    clsGL π h = cl0 π := by sorry
