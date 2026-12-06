-- Prove2me | Theorems.hex_53.hex_c0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isCsd_of_isSpehOf_97f910c748ca
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isCsd_of_isSpehOf_97f910c748ca
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:15:17.321064+00:00
-- url     : https://prove2.me/theorems/53c06930-d621-5b1b-86ff-030e76e0cdc9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Used is Csd of is Speh Of 97f910c748ca: P2 M Global Theory Companion Theory Hypotheses  Used is Csd of is Speh Of 97f910c748ca
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Used is Csd of is Speh Of 97f910c748ca construction uses the P2 M Global Theory Companion Theory Hypotheses  Used is Csd of is Speh Of 97f910c748ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BaseChangeSpehOfDiscreteSeries.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/BaseChangeSpehOfDiscreteSeries.lean#L48-L52

import Mathlib
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicRepIsobaricDecomposition
import Definitions.hex_c3.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BaseChangeSpehOfDiscreteSeries
import Theorems.hex_63.hex_de.Thm_GlobalTheory_DiscSpec_isCsd_of_isSpehOf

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
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isCsd_of_isSpehOf_97f910c748ca (H : GlobalTheory.CompanionTheory.Hypotheses₂.DiscreteSpectrumUsed) {E : Type} [Field E] [NumberField E]
    [IsCMField E] {N a d : ℕ} (hN : 1 ≤ N) {V : Submodule ℂ (Sm E N)} (hV : IsDiscrete V)
    (hc : IsCsdGL V) {π : CuspSub E a} (hπ : IsNormalised π) (h : IsSpehOf V π d) : π.IsCsd := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Used».«isCsd_of_isSpehOf» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isCsd_of_isSpehOf_97f910c748ca
