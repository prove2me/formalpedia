-- Prove2me | Theorems.hex_80.hex_9c.Thm_GlobalTheory_EtC_MonoEpi_sec_ext
-- name    : GlobalTheory.EtC.MonoEpi.sec_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:39.166142+00:00
-- url     : https://prove2.me/theorems/809c8376-72f7-5baa-8508-12cfb74c6187
-- title:
--   Mono Epi: sec ext
-- statement:
--   The Mono Epi construction uses the sec ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigEtaleModuleSheafMonoEpiIffSections.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigEtaleModuleSheafMonoEpiIffSections.lean#L14-L17

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MonoEpi
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.MonoEpi.sec_ext {F G : Shv R} (φ ψ : F ⟶ G) (h : ∀ U (a : Sec F U), Sec.map φ a = Sec.map ψ a) : φ = ψ := by sorry
