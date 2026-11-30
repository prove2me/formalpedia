-- Prove2me | Theorems.hex_b3.hex_2e.Thm_PositivityTheory_Groth_GrothendieckRing_bil_single
-- name    : PositivityTheory.Groth.GrothendieckRing.bil_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:30:46.735038+00:00
-- url     : https://prove2.me/theorems/b32eb850-669d-5033-8b5d-c6231765a424
-- title:
--   Grothendieck Ring: bil single
-- statement:
--   The Grothendieck Ring construction uses the bil single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/SingleEqSmulSingle.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/SingleEqSmulSingle.lean#L64-L65

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_7a.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_SingleEqSmulSingle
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.Groth.GrothendieckRing
variable {ι M : Type*} [AddCommGroup M]
variable (C : ι → ι → M)

theorem PositivityTheory.Groth.GrothendieckRing.bil_single (x y : ι) : bil C (Finsupp.single x 1) (Finsupp.single y 1) = C x y := by sorry
