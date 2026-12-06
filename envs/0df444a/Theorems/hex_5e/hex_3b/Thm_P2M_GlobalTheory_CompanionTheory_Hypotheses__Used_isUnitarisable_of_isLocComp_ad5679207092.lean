-- Prove2me | Theorems.hex_5e.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isUnitarisable_of_isLocComp_ad5679207092
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isUnitarisable_of_isLocComp_ad5679207092
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:15:02.202717+00:00
-- url     : https://prove2.me/theorems/5e3baecc-b8dc-594c-b3f2-58d7c160f9b4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Used is Unitarisable of is Loc Comp ad5679207092: P2 M Global Theory Companion Theory Hypotheses  Used is Unitarisable of is Loc Comp ad5679207092
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Used is Unitarisable of is Loc Comp ad5679207092 construction uses the P2 M Global Theory Companion Theory Hypotheses  Used is Unitarisable of is Loc Comp ad5679207092 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BaseChangeSpehOfDiscreteSeries.lean#L62-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BaseChangeSpehOfDiscreteSeries.lean#L62-L72

import Mathlib
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicRepIsobaricDecomposition
import Definitions.hex_c3.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BaseChangeSpehOfDiscreteSeries
import Theorems.hex_37.hex_e2.Thm_GlobalTheory_BcSpehProof_isUnitarisable_of_isLocComp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Used
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.BcSpehProof
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isUnitarisable_of_isLocComp_ad5679207092 (H : GlobalTheory.CompanionTheory.Hypotheses₂.DiscreteSpectrumUsed) {E : Type} [Field E] [NumberField E]
    [IsCMField E] {a : ℕ} (ha : 1 ≤ a) (P : CuspSub E a) (hP : GlobalTheory.DiscSpec.IsNormalised P)
    (w : HeightOneSpectrum (𝓞 E)) (ρ : LocIrr w a) (hρ : P.IsLocComp w ρ) : IsUnitarisable ρ.ρ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Used».«isUnitarisable_of_isLocComp» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isUnitarisable_of_isLocComp_ad5679207092
