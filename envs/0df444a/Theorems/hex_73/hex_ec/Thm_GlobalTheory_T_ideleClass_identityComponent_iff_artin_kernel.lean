-- Prove2me | Theorems.hex_73.hex_ec.Thm_GlobalTheory_T_ideleClass_identityComponent_iff_artin_kernel
-- name    : GlobalTheory.T.ideleClass_identityComponent_iff_artin_kernel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:02.796666+00:00
-- url     : https://prove2.me/theorems/73ecb5b1-9d5e-5500-a245-0b429a3727ee
-- title:
--   T: idele Class identity Component iff artin kernel
-- statement:
--   The T construction uses the idele Class identity Component iff artin kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleClassIdentityComponentIffArtinKernelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleClassIdentityComponentIffArtinKernelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_22.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleClassIdentityComponentIffArtinKernel
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_46.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleClassIdentityComponentIffArtinKernelStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ideleClass_identityComponent_iff_artin_kernel : ∀ {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {art : Ideles K →* GlobalTheory.HeckeGal.Gab K Ω}, GlobalTheory.HeckeGal.IsGlobalArtin art → ∀ s : Ideles K, (QuotientGroup.mk s : IdeleClassGroup K) ∈ connectedComponent (1 : IdeleClassGroup K) ↔ art s = 1 := by sorry
