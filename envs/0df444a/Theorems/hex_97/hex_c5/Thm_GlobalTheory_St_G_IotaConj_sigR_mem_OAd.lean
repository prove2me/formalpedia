-- Prove2me | Theorems.hex_97.hex_c5.Thm_GlobalTheory_St_G_IotaConj_sigR_mem_OAd
-- name    : GlobalTheory.St.G.IotaConj.sigR_mem_OAd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:10:53.019281+00:00
-- url     : https://prove2.me/theorems/97c58824-30b9-5d9e-b84f-35a13c3b229e
-- title:
--   Iota Conj: sig R mem OAd
-- statement:
--   The Iota Conj construction uses the sig R mem OAd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SigRMemOAd.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SigRMemOAd.lean#L16-L31

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
import Definitions.hex_2d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigRMemOAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.IotaConj

theorem GlobalTheory.St.G.IotaConj.sigR_mem_OAd {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {a : E ⊗[F] Ad F} (ha : a ∈ OAd F E) : sigR σ (Ad F) a ∈ OAd F E := by sorry
