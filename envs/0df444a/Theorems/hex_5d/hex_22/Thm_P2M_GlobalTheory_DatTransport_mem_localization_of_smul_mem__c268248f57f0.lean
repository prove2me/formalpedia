-- Prove2me | Theorems.hex_5d.hex_22.Thm_P2M_GlobalTheory_DatTransport_mem_localization_of_smul_mem__c268248f57f0
-- name    : P2M_GlobalTheory_DatTransport_mem_localization_of_smul_mem__c268248f57f0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:12:05.399774+00:00
-- url     : https://prove2.me/theorems/5d225003-5745-50b1-b39f-67056c10defb
-- title:
--   P2 M Global Theory Dat Transport mem localization of smul mem  c268248f57f0: P2 M Global Theory Dat Transport mem localization of smul mem  c268248f57f0
-- statement:
--   The P2 M Global Theory Dat Transport mem localization of smul mem  c268248f57f0 construction uses the P2 M Global Theory Dat Transport mem localization of smul mem  c268248f57f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L15-L18

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
import Theorems.hex_ff.hex_08.Thm_P2M_Formalism_L2_Col_ChainCounts_mem_localization_of_smul_mem__f04ca9c88b1f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_DatTransport_mem_localization_of_smul_mem__c268248f57f0 {W : Type} [AddCommGroup W] [Module (𝓞 E) W] (q : Ideal (𝓞 E)) [q.IsPrime] (L : Submodule (𝓞 E) W)
    {t : 𝓞 E} (ht : t ∈ q.primeCompl) {v : W} (h : t • v ∈ Formalism.HermitianLatticesTheory.localization₂ q L) : v ∈ Formalism.HermitianLatticesTheory.localization₂ q L := by sorry

alias «GlobalTheory».«DatTransport».«mem_localization_of_smul_mem₂» := P2M_GlobalTheory_DatTransport_mem_localization_of_smul_mem__c268248f57f0
