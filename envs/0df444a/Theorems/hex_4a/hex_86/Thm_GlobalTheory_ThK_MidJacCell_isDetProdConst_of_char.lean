-- Prove2me | Theorems.hex_4a.hex_86.Thm_GlobalTheory_ThK_MidJacCell_isDetProdConst_of_char
-- name    : GlobalTheory.ThK.MidJacCell.isDetProdConst_of_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:22:25.13609+00:00
-- url     : https://prove2.me/theorems/4a86e04c-190c-529b-b3d2-8816e2c73589
-- title:
--   Mid Jac Cell: is Det Prod Const of char
-- statement:
--   The Mid Jac Cell construction uses the is Det Prod Const of char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetSubquotientCharExists.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetSubquotientCharExists.lean#L35-L46

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_6f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientTwistFiltration
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationSigmaEquivReindexStatement
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientCharExists
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.MidJacCell
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ThK.MidJacCell.isDetProdConst_of_char {n : ℕ} (s : Fin 2 → ℕ) (e : (Σ i, Fin (s i)) ≃ Fin n)
    (ψ : Levi k (fun i => Fin (s i)) →* ℂˣ) (χ₁ χ₂ : kˣ →* ℂˣ)
    (hψ : ∀ z, ψ z = χ₁ (Matrix.GeneralLinearGroup.det (z 0)) * χ₂ (Matrix.GeneralLinearGroup.det (z 1)))
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V)
    (hπ : IsSubquotient π (parInd e (ofChar ψ))) : IsDetProdConst (s 0) (s 1) χ₁ χ₂ π := by sorry
