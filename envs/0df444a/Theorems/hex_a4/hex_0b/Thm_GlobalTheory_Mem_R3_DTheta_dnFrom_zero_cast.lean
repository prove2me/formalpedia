-- Prove2me | Theorems.hex_a4.hex_0b.Thm_GlobalTheory_Mem_R3_DTheta_dnFrom_zero_cast
-- name    : GlobalTheory.Mem.R3.DTheta.dnFrom_zero_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:49:01.226763+00:00
-- url     : https://prove2.me/theorems/a40b4c48-2c2d-5bf1-919a-6f88a60146da
-- title:
--   DTheta: dn From zero cast
-- statement:
--   The DTheta construction uses the dn From zero cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorSmallestSpaceForms.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorSmallestSpaceForms.lean#L38-L44

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]

theorem GlobalTheory.Mem.R3.DTheta.dnFrom_zero_cast (C : ChainReal D) (b : Bool) (μ : D.what₂.Tup)
    (io : ∀ k, C.CC b μ (k + 1) →ₗ[ℂ] C.CC b μ k) :
    ∀ (n : ℕ) (h : n = 0) (y : C.CC b μ n),
      ((Lift.dnFrom (C.CC b μ) io n y : C.CC b μ 0) : C.Amb 0) = cast (congrArg C.Amb h) (y : C.Amb n) := by sorry
