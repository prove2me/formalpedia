-- Prove2me | Theorems.hex_c6.hex_d6.Thm_GlobalTheory_UnipMassHerm_form_smul_mat
-- name    : GlobalTheory.UnipMassHerm.form_smul_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:36:42.645139+00:00
-- url     : https://prove2.me/theorems/c6d6a3a4-c8b3-5add-986d-4734983d881e
-- title:
--   Unip Mass Herm: form smul mat
-- statement:
--   The Unip Mass Herm construction uses the form smul mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentFundamentalDomainExists.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentFundamentalDomainExists.lean#L52-L55

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipMassHerm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipMassHerm.form_smul_mat (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (δ : E) (v w : Fin n → E) :
    form σ (δ • J) v w = δ * form σ J v w := by sorry
