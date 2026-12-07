-- Prove2me | Theorems.hex_d7.hex_9b.Thm_GlobalTheory_DelEps_trW_indOf_self
-- name    : GlobalTheory.DelEps.trW_indOf_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:48.632824+00:00
-- url     : https://prove2.me/theorems/d79b63d0-4f3a-523c-b26a-a06cdc36608e
-- title:
--   Del Eps: tr W ind Of self
-- statement:
--   The Del Eps construction uses the tr W ind Of self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocExtProper.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLocExtProper.lean#L43-L47

import Mathlib
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Definitions.hex_88.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTransportFieldIso
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocExtProper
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

theorem GlobalTheory.DelEps.trW_indOf_self {h : IsPlaceOver A v} (ξ : Weil h →* ℂˣ) (hξ : GlobalTheory.WeilDeligne.IsSmooth ξ) (σ : Weil h) :
    trW (indOf (LocExt.self h) ξ hξ) σ = trW (WD.lpOfChar h ξ hξ) σ := by sorry
