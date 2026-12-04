-- Prove2me | Theorems.hex_49.hex_e0.Thm_GlobalTheory_HeightCounting_FormsStep_phiLop_eLop_piLop
-- name    : GlobalTheory.HeightCounting.FormsStep.phiLop_eLop_piLop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:05.141554+00:00
-- url     : https://prove2.me/theorems/49e039ff-5643-5bac-8612-64841fc84a96
-- title:
--   Forms Step: phi Lop e Lop pi Lop
-- statement:
--   The Forms Step construction uses the phi Lop e Lop pi Lop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckePolyMulCentralIdempotentMulGenericProjector.lean#L92-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckePolyMulCentralIdempotentMulGenericProjector.lean#L92-L113

import Definitions.hex_f5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvRoots
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_5a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupEigenspaceEqTopOfAeval
import Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckePolyMulCentralIdempotentMulGenericProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep

theorem GlobalTheory.HeightCounting.FormsStep.phiLop_eLop_piLop : ∀ (D : D7) (S : RatDat D.ntw) (In : RatIn D S) (j k : ℕ) (P : PlE D.host), 1 ≤ j → j ≤ D.R.m → 1 ≤ k → k ≤ D.R.r →
    IsSplitPl D.host P → P ∉ In.Sb → phiLop D S In j k P * eLop D S j * piLop D S In.θ j = 0 := by sorry
