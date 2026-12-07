-- Prove2me | Theorems.hex_c0.hex_a7.Thm_GlobalTheory_EtaCMType_exists_eta_cmType
-- name    : GlobalTheory.EtaCMType.exists_eta_cmType
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:19:57.605885+00:00
-- url     : https://prove2.me/theorems/c0a78003-7cf1-58fa-a485-c893e25d9aac
-- title:
--   Eta CMType: exists eta cm Type
-- statement:
--   The Eta CMType construction uses the exists eta cm Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaCmType.lean#L39-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaCmType.lean#L39-L72

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterPhaseTypeCmStatement
import Definitions.hex_3a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmQuadraticCharacterEqProdRealSignsStatement
import Definitions.hex_02.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterExtendingBaseCharacteStatement
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaCmType
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.EtaCMType

theorem GlobalTheory.EtaCMType.exists_eta_cmType : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∃ η : (AF F ⊗[F] E)ˣ →* Circle, IsHeckeCharF η ∧ ResEtaF η 1 ∧ HasExp B.emb η (fun _ => 1) := by sorry
