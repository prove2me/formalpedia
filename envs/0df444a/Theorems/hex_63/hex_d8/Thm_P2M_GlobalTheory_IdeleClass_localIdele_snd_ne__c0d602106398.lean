-- Prove2me | Theorems.hex_63.hex_d8.Thm_P2M_GlobalTheory_IdeleClass_localIdele_snd_ne__c0d602106398
-- name    : P2M_GlobalTheory_IdeleClass_localIdele_snd_ne__c0d602106398
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:14:10.913471+00:00
-- url     : https://prove2.me/theorems/63d86fd7-8c9c-5ae4-9e2c-a58140469ccf
-- title:
--   P2 M Global Theory Idele Class local Idele snd ne  c0d602106398: P2 M Global Theory Idele Class local Idele snd ne  c0d602106398
-- statement:
--   The P2 M Global Theory Idele Class local Idele snd ne  c0d602106398 construction uses the P2 M Global Theory Idele Class local Idele snd ne  c0d602106398 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernel.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdeleClassGroupHomOpenKernel.lean#L20-L24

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

theorem P2M_GlobalTheory_IdeleClass_localIdele_snd_ne__c0d602106398 (v w : HeightOneSpectrum (𝓞 E)) (h : w ≠ v) (x : (v.adicCompletion E)ˣ) :
    ((localIdele E v x : Ideles E) : AdeleRing (𝓞 E) E).2 w = 1 := by sorry

alias «GlobalTheory».«IdeleClass».«localIdele_snd_ne'» := P2M_GlobalTheory_IdeleClass_localIdele_snd_ne__c0d602106398
