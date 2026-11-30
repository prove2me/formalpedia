-- Prove2me | Theorems.hex_73.hex_b6.Thm_GlobalTheory_FockCompare_RealChart_adele_tensor_ext
-- name    : GlobalTheory.FockCompare.RealChart.adele_tensor_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:37:53.380067+00:00
-- url     : https://prove2.me/theorems/73b67e88-f55c-5af9-8246-5701fc6a11b5
-- title:
--   Real Chart: adele tensor ext
-- statement:
--   The Real Chart construction uses the adele tensor ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIsArchimedeanAdeleChartOfRealChart.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIsArchimedeanAdeleChartOfRealChart.lean#L46-L50

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.RealChart

theorem GlobalTheory.FockCompare.RealChart.adele_tensor_ext {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (a : AF F ⊗[F] E)
    (h1 : Algebra.TensorProduct.map (fstA F) (AlgHom.id F E) a = 0)
    (h2 : Algebra.TensorProduct.map (sndA F) (AlgHom.id F E) a = 0) : a = 0 := by sorry
