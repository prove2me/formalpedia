-- Prove2me | Theorems.hex_5e.hex_32.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameNormalVectorScalars_agree_pair
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars.agree_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:45:08.819007+00:00
-- url     : https://prove2.me/theorems/5e3214eb-cba1-5fa2-9a4b-7ecbc3361c85
-- title:
--   Class Frame Normal Vector Scalars: agree pair
-- statement:
--   The Class Frame Normal Vector Scalars construction uses the agree pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ScalarAgreeRatCOfScalT.lean#L61-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ScalarAgreeRatCOfScalT.lean#L61-L165

import Mathlib
import Definitions.hex_90.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_FrameZEqLinZu
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_e7.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGenerators_ScalarEquivOfGen
import Definitions.hex_a2.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ScalarAgreeRatCOfScalT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
  Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition Formalism.L2.SG.Pf.RowForm.ClassFrameFirstNormalAdjugate
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
variable (s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameNormalVectorScalars.agree_pair (s₁ s₂ : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'))
    (hG₁ : (Y.tO u u').G s₁ ≠ 0) (hG₂ : (Y.tO u u').G s₂ ≠ 0) (hl : s₁.lam = s₂.lam)
    (hs0 : Lat.s0 s₁.lam (lf D (X.Fu u)) s₁.frame s₂.frame (s₂.lin * s₁.lin⁻¹) D.R.k = 1)
    (hsc : IsScalar s₁.lam (lf D (X.Fu u)) s₁.frame s₂.frame (s₂.lin * s₁.lin⁻¹)) :
    nu1E X u u' (Mof X Y u u' s₁) - nu1E X u u' (Mof X Y u u' s₂) ∈ WperpE X u ∧
      nu2E X u u' (Mof X Y u u' s₁) (Miof X Y u u' s₁) - nu2E X u u' (Mof X Y u u' s₂) (Miof X Y u u' s₂) ∈
        WperpE X u' ∧
      ∀ y₂, orthogonalComplementRational X u u' (Mof X Y u u' s₂) y₂ →
        ∃ y₁, orthogonalComplementRational X u u' (Mof X Y u u' s₁) y₁ ∧ y₁ - y₂ ∈ WperpE X u ∧
          Miof X Y u u' s₁ *ᵥ y₁ - Miof X Y u u' s₂ *ᵥ y₂ ∈ WperpE X u' := by sorry
