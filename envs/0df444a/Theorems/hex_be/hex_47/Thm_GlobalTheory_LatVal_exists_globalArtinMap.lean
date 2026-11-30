-- Prove2me | Theorems.hex_be.hex_47.Thm_GlobalTheory_LatVal_exists_globalArtinMap
-- name    : GlobalTheory.LatVal.exists_globalArtinMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:26:54.808149+00:00
-- url     : https://prove2.me/theorems/be4768d6-18ef-59ee-9ede-d0931a5e8686
-- title:
--   Lat Val: exists global Artin Map
-- statement:
--   The Lat Val construction uses the exists global Artin Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodExistenceCm.lean#L32-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodExistenceCm.lean#L32-L79

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_08.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousBijectiveAbelianizationOfAlgEquiStatement
import Definitions.hex_46.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleClassIdentityComponentIffArtinKernelStatement
import Definitions.hex_44.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobAtRestrictFiniteAbelianSubextensionStatement
import Definitions.hex_d5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaRestrictFiniteAbelianUnramifiedEqOneStatement
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUniformiserAtIffAdicCompletionIsUnifAtStatement
import Definitions.hex_53.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedIdeleEqLocalIdeleStatement
import Definitions.hex_30.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmCurveTorsionTransportSecondPeriodStatement
import Definitions.hex_88.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodExistenceCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LatVal
open Neutral.B1

theorem GlobalTheory.LatVal.exists_globalArtinMap {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {Ω : Type}
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {art : Ideles K →* GlobalTheory.HeckeGal.Gab K Ω}
    (ha : GlobalTheory.HeckeGal.IsGlobalArtin art) (e : Ω ≃ₐ[K] AlgebraicClosure K) :
    ∃ Art : IdeleClassGroup K →* Field.absoluteGaloisGroupAbelianization K, IsGlobalArtinMap K Art ∧
      ∀ (s : Ideles K) (σ : Formalism.ConjugateSelfDual.G K Ω), (art s)⁻¹ = GlobalTheory.HeckeGal.toAb K Ω σ →
        Art (QuotientGroup.mk s) = Neutral.B1.toAb K ((e.symm.trans σ).trans e) := by sorry
