-- Prove2me | Theorems.hex_cc.hex_47.Thm_P2M_GlobalTheory_AdSpan_Refock_pureTensorL_comm__4cc861fa8ad4
-- name    : P2M_GlobalTheory_AdSpan_Refock_pureTensorL_comm__4cc861fa8ad4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:50.473294+00:00
-- url     : https://prove2.me/theorems/cc470417-453e-5193-9ebf-a9cddf508225
-- title:
--   P2 M Global Theory Ad Span Refock pure Tensor L comm  4cc861fa8ad4: P2 M Global Theory Ad Span Refock pure Tensor L comm  4cc861fa8ad4
-- statement:
--   The P2 M Global Theory Ad Span Refock pure Tensor L comm  4cc861fa8ad4 construction uses the P2 M Global Theory Ad Span Refock pure Tensor L comm  4cc861fa8ad4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialVectorsReframeSource.lean#L214-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockPolynomialVectorsReframeSource.lean#L214-L220

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.Refock
variable {D : D7} {S T : HSp D} (b : Module.Basis (Fin S.rank) D.host.E S.V)

theorem P2M_GlobalTheory_AdSpan_Refock_pureTensorL_comm__4cc861fa8ad4 {ι X Y : Type} (A : ι → (X → ℂ) → (X → ℂ)) (A' : ι → (Y → ℂ) → (Y → ℂ))
    (H : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (hA : ∀ i g, A' i (H g) = H (A i g)) (f : X → ℂ) (P : MvPolynomial ι ℂ) :
    pureTensorL A' (H f) P = H (pureTensorL A f P) := by sorry

alias «GlobalTheory».«AdSpan».«Refock».«pureTensorL_comm'» := P2M_GlobalTheory_AdSpan_Refock_pureTensorL_comm__4cc861fa8ad4
