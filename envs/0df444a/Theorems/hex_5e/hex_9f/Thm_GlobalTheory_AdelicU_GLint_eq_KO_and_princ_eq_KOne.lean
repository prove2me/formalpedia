-- Prove2me | Theorems.hex_5e.hex_9f.Thm_GlobalTheory_AdelicU_GLint_eq_KO_and_princ_eq_KOne
-- name    : GlobalTheory.AdelicU.GLint_eq_KO_and_princ_eq_KOne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:13:16.121063+00:00
-- url     : https://prove2.me/theorems/5e9f1729-4749-5fe1-8c98-a0e67911ca4a
-- title:
--   Adelic U: GLint eq KO and princ eq KOne
-- statement:
--   The Adelic U construction uses the GLint eq KO and princ eq KOne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/GLintEqKOAndPrincEqKOne.lean#L677-L695
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/GLintEqKOAndPrincEqKOne.lean#L677-L695

import Mathlib
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (bc stabGL GLint princ cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
open ValuativeRel

theorem GlobalTheory.AdelicU.GLint_eq_KO_and_princ_eq_KOne (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    letI := GlobalTheory.LocalData.complRel v
    haveI := GlobalTheory.LocalData.isLocalField v
    GLint (Fin n) (v.adicCompletionIntegers F).toSubring = GlobalTheory.SplitWeil.KO (Fv F v) (Fin n) ∧
      princ (v.adicCompletionIntegers F).subtype (IsLocalRing.maximalIdeal _) = GlobalTheory.SplitWeil.KOne (Fv F v) (Fin n) := by sorry
