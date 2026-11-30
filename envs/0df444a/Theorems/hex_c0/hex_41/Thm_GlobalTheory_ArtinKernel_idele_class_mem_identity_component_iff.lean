-- Prove2me | Theorems.hex_c0.hex_41.Thm_GlobalTheory_ArtinKernel_idele_class_mem_identity_component_iff
-- name    : GlobalTheory.ArtinKernel.idele_class_mem_identity_component_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:57.24685+00:00
-- url     : https://prove2.me/theorems/c041d8c3-7015-5072-98ea-e6d0684fdbca
-- title:
--   Artin Kernel: idele class mem identity component iff
-- statement:
--   The Artin Kernel construction uses the idele class mem identity component iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleClassIdentityComponentIffArtinKernel.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleClassIdentityComponentIffArtinKernel.lean#L89-L93

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_22.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleClassIdentityComponentIffArtinKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ArtinKernel
variable {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

theorem GlobalTheory.ArtinKernel.idele_class_mem_identity_component_iff :
    ∀ {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      {art : Ideles K →* GlobalTheory.HeckeGal.Gab K Ω}, GlobalTheory.HeckeGal.IsGlobalArtin art → ∀ s : Ideles K,
      (QuotientGroup.mk s : IdeleClassGroup K) ∈ connectedComponent (1 : IdeleClassGroup K) ↔ art s = 1 := by sorry
