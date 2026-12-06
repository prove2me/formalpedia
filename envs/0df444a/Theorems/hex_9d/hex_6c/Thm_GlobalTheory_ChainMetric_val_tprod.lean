-- Prove2me | Theorems.hex_9d.hex_6c.Thm_GlobalTheory_ChainMetric_val_tprod
-- name    : GlobalTheory.ChainMetric.val_tprod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:44:42.617514+00:00
-- url     : https://prove2.me/theorems/9d6cd5df-207a-5328-a500-ecdb4c3a1d7a
-- title:
--   Chain Metric: val tprod
-- statement:
--   The Chain Metric construction uses the val tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainInnerProductsExistOfRapidDecay.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainInnerProductsExistOfRapidDecay.lean#L88-L90

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_4d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInnerProductSmoothVectorsTensorStatement
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainInnerProductsExistOfRapidDecay
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ChainMetric
variable {D : D7}

theorem GlobalTheory.ChainMetric.val_tprod {V' : HSp D} {S' : D.what₂.Tau → SPar} {M' : DSModel V' S'} (x : (⨂[ℂ] τ, M'.sm τ) →ₗ[ℂ] (GA D V' → ℂ))
    (v : M'.Vec) : x (PiTensorProduct.tprod ℂ v) = PiTensorProduct.lift.symm x v := by sorry
