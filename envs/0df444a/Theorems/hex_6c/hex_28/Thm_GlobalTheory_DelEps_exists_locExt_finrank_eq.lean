-- Prove2me | Theorems.hex_6c.hex_28.Thm_GlobalTheory_DelEps_exists_locExt_finrank_eq
-- name    : GlobalTheory.DelEps.exists_locExt_finrank_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:50.836481+00:00
-- url     : https://prove2.me/theorems/6c28b5a0-1214-5125-9f24-2249d2cfdc23
-- title:
--   Del Eps: exists loc Ext finrank eq
-- statement:
--   The Del Eps construction uses the exists loc Ext finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsLocExtFinrankEq.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsLocExtFinrankEq.lean#L91-L109

import Mathlib
import Definitions.hex_e0.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConstantsExist_8420076794aca119
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalExtensionOfFiniteIndexWeilSubgroup
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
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
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelEps
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
attribute [instance] LocExt.fld LocExt.nf LocExt.alg LocExt.cl LocExt.algK LocExt.tow
variable {h : IsPlaceOver A v} {ψ : AddChar (v.adicCompletion K) Circle}

theorem GlobalTheory.DelEps.exists_locExt_finrank_eq (h : IsPlaceOver A v) (d : ℕ) (hd : 0 < d) :
    ∃ E : LocExt h, Module.finrank K E.L = d := by sorry
