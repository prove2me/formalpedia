-- Prove2me | Theorems.hex_b7.hex_2b.Thm_GlobalTheory_SiegelAvgInv_rho_diag_add
-- name    : GlobalTheory.SiegelAvgInv.rho_diag_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:49:42.876878+00:00
-- url     : https://prove2.me/theorems/b72b451e-d296-539a-b955-3d7acf2e4619
-- title:
--   Siegel Avg Inv: rho diag add
-- statement:
--   The Siegel Avg Inv construction uses the rho diag add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AvgFormRhoDiagEq.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AvgFormRhoDiagEq.lean#L51-L60

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsAdaptedPlaneStatement
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_1b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormRhoDiagEq
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl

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
open GlobalTheory GlobalTheory.SiegelAvgInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SiegelAvgInv.rho_diag_add (σ : E →ₐ[F] E) {m n : ℕ} {JA : Matrix (Fin m) (Fin m) (AE F E)}
    {JB : Matrix (Fin n) (Fin n) (AE F E)} {κ : Type} [Fintype κ]
    (dd : Darboux (symp (cA σ) (-1) JA (dbl JB)) κ) (ψ : AddChar (AF F) ℂ)
    (A A' : Matrix (Fin m) (Fin n) (AE F E)) (φ : (κ → AF F) → ℂ) :
    dd.rho ψ (A * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E))ᵀ)
        (dd.rho ψ (A' * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E))ᵀ) φ) =
      dd.rho ψ ((A + A') * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E))ᵀ) φ := by sorry
