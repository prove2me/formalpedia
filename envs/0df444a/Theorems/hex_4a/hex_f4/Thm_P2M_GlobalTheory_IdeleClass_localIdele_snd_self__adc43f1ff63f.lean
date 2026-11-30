-- Prove2me | Theorems.hex_4a.hex_f4.Thm_P2M_GlobalTheory_IdeleClass_localIdele_snd_self__adc43f1ff63f
-- name    : P2M_GlobalTheory_IdeleClass_localIdele_snd_self__adc43f1ff63f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:14:12.254724+00:00
-- url     : https://prove2.me/theorems/4af4a577-9032-5f44-a0f0-da5797292303
-- title:
--   P2 M Global Theory Idele Class local Idele snd self  adc43f1ff63f: P2 M Global Theory Idele Class local Idele snd self  adc43f1ff63f
-- statement:
--   The P2 M Global Theory Idele Class local Idele snd self  adc43f1ff63f construction uses the P2 M Global Theory Idele Class local Idele snd self  adc43f1ff63f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernel.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernel.lean#L14-L18

import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IdeleClass
variable (E : Type) [Field E] [NumberField E]

theorem P2M_GlobalTheory_IdeleClass_localIdele_snd_self__adc43f1ff63f (v : HeightOneSpectrum (𝓞 E)) (x : (v.adicCompletion E)ˣ) :
    ((localIdele E v x : Ideles E) : AdeleRing (𝓞 E) E).2 v = x := by sorry

alias «GlobalTheory».«IdeleClass».«localIdele_snd_self'» := P2M_GlobalTheory_IdeleClass_localIdele_snd_self__adc43f1ff63f
