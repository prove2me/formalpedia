-- Prove2me | Theorems.hex_68.hex_f9.Thm_GlobalTheory_LocKerMod_FrameIdx_colHom_mulVec
-- name    : GlobalTheory.LocKerMod.FrameIdx.colHom_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:55:44.567268+00:00
-- url     : https://prove2.me/theorems/68f96944-3562-5a81-8d51-bb20cfce40a6
-- title:
--   Frame Idx: col Hom mul Vec
-- statement:
--   The Frame Idx construction uses the col Hom mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLatticeIndexCartanDecompositionEqNormPow.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLatticeIndexCartanDecompositionEqNormPow.lean#L31-L34

import Mathlib
import Definitions.hex_14.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdxAt
import Definitions.hex_7f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexIntegralMatricesCartanDoubleCoset
import Definitions.hex_b3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLatticeIndexCartanDecompositionEqNormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LFun (IsSplitChart IsInertChart KGL)
open GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.LocKerMod GlobalTheory.LocKerMod.FrameIdx
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.LocKerMod.FrameIdx.colHom_mulVec (P : Matrix (Fin n) (Fin n) K) (y : Fin n → K) :
    colHom (P *ᵥ y) = GlobalTheory.SplitIdx.mulL (n := 1) P (colHom y) := by sorry
