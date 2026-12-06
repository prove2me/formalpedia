-- Prove2me | Theorems.hex_7c.hex_90.Thm_GlobalTheory_T_openKernel_ideleCharacter_trivial_finitePart_one
-- name    : GlobalTheory.T.openKernel_ideleCharacter_trivial_finitePart_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:11:14.325115+00:00
-- url     : https://prove2.me/theorems/7c903b0b-6078-50f9-a58f-34b9fd964fd8
-- title:
--   T: open Kernel idele Character trivial finite Part one
-- statement:
--   The T construction uses the open Kernel idele Character trivial finite Part one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OpenKernelIdeleCharacterTrivialFinitePartOneStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OpenKernelIdeleCharacterTrivialFinitePartOneStatement.lean#L13-L14

import Mathlib
import Definitions.hex_ee.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OpenKernelIdeleCharacterTrivialFinitePartOne
import Mathlib
import Definitions.hex_55.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatMMemOfLeHalf
import Definitions.hex_cc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OpenKernelIdeleCharacterTrivialFinitePartOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member GlobalTheory.CoverHalf Formalism.IndefR.FWT Formalism.L2.DIV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.UnivCover
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.openKernel_ideleCharacter_trivial_finitePart_one : ∀ (D : D7) {A : Type} [Group A] (χ : (AE D)ˣ →* A), IsOpen (χ.ker : Set (AE D)ˣ) → ∀ x : (AE D)ˣ, finPart D (x : AE D) = 1 → χ x = 1 := by sorry
