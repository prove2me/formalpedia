-- Prove2me | Theorems.hex_a3.hex_26.Thm_GlobalTheory_CuspRep_norm_le_of_unip_variation
-- name    : GlobalTheory.CuspRep.norm_le_of_unip_variation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:21:19.430039+00:00
-- url     : https://prove2.me/theorems/a3268cf8-f528-5861-938f-175759f11c8c
-- title:
--   Cusp Rep: norm le of unip variation
-- statement:
--   The Cusp Rep construction uses the norm le of unip variation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormNormLeOfUnipotentVariation.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormNormLeOfUnipotentVariation.lean#L13-L31

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_17.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainRationalBlockUnipotentGLStatement
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_50.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormNormLeOfUnipotentVariation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
noncomputable section
open GlobalTheory GlobalTheory.CuspRep

theorem GlobalTheory.CuspRep.norm_le_of_unip_variation : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ψ : Sm E a),
    IsCuspForm ψ → ∀ s : ℕ, 0 < s → s < a → ∀ (g : GA E a) (e : ℝ),
      (∀ x : BlockIx a s → Ad E, ‖ψ.1 (unip x * g) - ψ.1 g‖ ≤ e) → ‖ψ.1 g‖ ≤ e := by sorry
