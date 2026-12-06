-- Prove2me | Theorems.hex_b8.hex_1b.Thm_P2M_GlobalTheory_BcSpehProof_isUnitarisable_of_equiv__f020ac14575b
-- name    : P2M_GlobalTheory_BcSpehProof_isUnitarisable_of_equiv__f020ac14575b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:47:02.192749+00:00
-- url     : https://prove2.me/theorems/b81b5bc5-8d52-5fde-ae98-95f3929542ce
-- title:
--   P2 M Global Theory Bc Speh Proof is Unitarisable of equiv  f020ac14575b: P2 M Global Theory Bc Speh Proof is Unitarisable of equiv  f020ac14575b
-- statement:
--   The P2 M Global Theory Bc Speh Proof is Unitarisable of equiv  f020ac14575b construction uses the P2 M Global Theory Bc Speh Proof is Unitarisable of equiv  f020ac14575b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeSpehOfDiscreteSeries.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeSpehOfDiscreteSeries.lean#L36-L46

import Mathlib
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_95.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotientsStatement
import Definitions.hex_f7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitarisStatement
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicWeightOfAutomorphicDefiniteUnitarStatement
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BcSpehProof

theorem P2M_GlobalTheory_BcSpehProof_isUnitarisable_of_equiv__f020ac14575b {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} {σ : Representation ℂ G W}
    (φ : π.Equiv σ) (h : IsUnitarisable π) : IsUnitarisable σ := by sorry

alias «GlobalTheory».«BcSpehProof».«isUnitarisable_of_equiv'» := P2M_GlobalTheory_BcSpehProof_isUnitarisable_of_equiv__f020ac14575b
