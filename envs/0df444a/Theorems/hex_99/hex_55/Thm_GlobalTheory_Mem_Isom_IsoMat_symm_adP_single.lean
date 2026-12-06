-- Prove2me | Theorems.hex_99.hex_55.Thm_GlobalTheory_Mem_Isom_IsoMat_symm_adP_single
-- name    : GlobalTheory.Mem.Isom.IsoMat.symm_adP_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:46:26.776482+00:00
-- url     : https://prove2.me/theorems/99552be3-e784-5f5a-8818-752604e7f57d
-- title:
--   Iso Mat: symm ad P single
-- statement:
--   The Iso Mat construction uses the symm ad P single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandOperatorCommutesIsometry.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandOperatorCommutesIsometry.lean#L61-L67

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEq
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorCommutesIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open GlobalTheory.Mem.Isom.IsoMat
variable {D : D7} {V V' : HSp D} (I : IsoMat V V') {θ : InfF D}

theorem GlobalTheory.Mem.Isom.IsoMat.symm_adP_single (τ : D.what₂.Tau) (a b : Fin V'.rank) :
    I.symm.adP τ (Matrix.single a b 1) = ∑ c, ∑ d, (I.qT τ c a * I.pT τ b d) • (Matrix.single c d 1 : Matrix (Fin V.rank) (Fin V.rank) ℂ) := by sorry
