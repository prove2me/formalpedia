-- Prove2me | Theorems.hex_94.hex_8e.Thm_GlobalTheory_DblSiegelInv_iso_diag
-- name    : GlobalTheory.DblSiegelInv.iso_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:58:57.696373+00:00
-- url     : https://prove2.me/theorems/948e744b-e29c-536b-be5a-53d65a360037
-- title:
--   Dbl Siegel Inv: iso diag
-- statement:
--   The Dbl Siegel Inv construction uses the iso diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairEquivariance.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairEquivariance.lean#L33-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivariance
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblSiegelInv
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {c : S →ₐ[R] S}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {ξ : S} {JA : Matrix α α S} {JB : Matrix β β S} {κ : Type} [Fintype κ]

theorem GlobalTheory.DblSiegelInv.iso_diag {d : Darboux (symp (R := R) c ξ JA JB) κ} {dd : Darboux (symp (R := R) c ξ JA (dbl JB)) (κ ⊕ κ)}
    (hdd : IsDblCoord c ξ JA JB d dd) (A A' : Matrix α β S) :
    (dd.e (A * (diagCols β : Matrix (β ⊕ β) β S)ᵀ)).1 ⬝ᵥ (dd.e (A' * (diagCols β : Matrix (β ⊕ β) β S)ᵀ)).2 =
      (dd.e (A' * (diagCols β : Matrix (β ⊕ β) β S)ᵀ)).1 ⬝ᵥ (dd.e (A * (diagCols β : Matrix (β ⊕ β) β S)ᵀ)).2 := by sorry
