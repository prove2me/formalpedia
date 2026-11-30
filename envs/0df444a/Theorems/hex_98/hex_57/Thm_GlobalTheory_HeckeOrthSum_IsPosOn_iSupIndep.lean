-- Prove2me | Theorems.hex_98.hex_57.Thm_GlobalTheory_HeckeOrthSum_IsPosOn_iSupIndep
-- name    : GlobalTheory.HeckeOrthSum.IsPosOn.iSupIndep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:14:24.216283+00:00
-- url     : https://prove2.me/theorems/9857ea9d-80c3-593a-9097-2c29bbbfa81b
-- title:
--   Is Pos On: i Sup Indep
-- statement:
--   The Is Pos On construction uses the i Sup Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ISupIInfEigenspaceEqTop.lean#L131-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ISupIInfEigenspaceEqTop.lean#L131-L150

import Mathlib
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeOrthSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X I : Type} [AddCommGroup X] [Module ℂ X]
variable {Y : Submodule ℂ X} {B : X → X → ℂ}

theorem GlobalTheory.HeckeOrthSum.IsPosOn.iSupIndep (h : IsPosOn Y B) (part : I → Submodule ℂ X) (hle : ∀ i, part i ≤ Y)
    (horth : ∀ i k, i ≠ k → ∀ x ∈ part i, ∀ y ∈ part k, B x y = 0) : iSupIndep part := by sorry
