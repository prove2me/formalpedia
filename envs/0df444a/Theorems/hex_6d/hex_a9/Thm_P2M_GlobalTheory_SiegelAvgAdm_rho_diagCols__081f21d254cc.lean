-- Prove2me | Theorems.hex_6d.hex_a9.Thm_P2M_GlobalTheory_SiegelAvgAdm_rho_diagCols__081f21d254cc
-- name    : P2M_GlobalTheory_SiegelAvgAdm_rho_diagCols__081f21d254cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:22.094276+00:00
-- url     : https://prove2.me/theorems/6da993bb-72db-5711-88e9-65ae7aae3112
-- title:
--   P2 M Global Theory Siegel Avg Adm rho diag Cols  081f21d254cc: P2 M Global Theory Siegel Avg Adm rho diag Cols  081f21d254cc
-- statement:
--   The P2 M Global Theory Siegel Avg Adm rho diag Cols  081f21d254cc construction uses the P2 M Global Theory Siegel Avg Adm rho diag Cols  081f21d254cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneInduction.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneInduction.lean#L19-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_c6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalInStatement
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_f6.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneLiftStatement
import Definitions.hex_2d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneInduction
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SiegelAvgAdm

theorem P2M_GlobalTheory_SiegelAvgAdm_rho_diagCols__081f21d254cc {a b : ℕ} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {JA : Matrix (Fin a) (Fin a) E} {JB : Matrix (Fin b) (Fin b) E} {κ : Type}
    [Fintype κ] {d : Darboux (symp (cA σ) (-1) (incM F JA) (incM F JB)) κ}
    {dd : Darboux (symp (cA σ) (-1) (incM F JA) (dbl (incM F JB))) (κ ⊕ κ)}
    (h : IsDblCoord (cA σ) (-1) (incM F JA) (incM F JB) d dd) (ψ : AddChar (AF F) ℂ)
    (z : Matrix (Fin a) (Fin b) (AE F E)) :
    dd.rho ψ (z * (diagCols (Fin b))ᵀ) =
      schr ψ (Sum.elim (d.e z).1 (d.e z).1, Sum.elim (d.e z).2 (-(d.e z).2)) := by sorry

alias «GlobalTheory».«SiegelAvgAdm».«rho_diagCols'» := P2M_GlobalTheory_SiegelAvgAdm_rho_diagCols__081f21d254cc
