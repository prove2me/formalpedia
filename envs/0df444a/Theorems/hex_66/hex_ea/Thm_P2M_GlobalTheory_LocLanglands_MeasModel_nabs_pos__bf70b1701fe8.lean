-- Prove2me | Theorems.hex_66.hex_ea.Thm_P2M_GlobalTheory_LocLanglands_MeasModel_nabs_pos__bf70b1701fe8
-- name    : P2M_GlobalTheory_LocLanglands_MeasModel_nabs_pos__bf70b1701fe8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:41:38.672766+00:00
-- url     : https://prove2.me/theorems/66eaf444-cc5d-4899-b38e-b5e2cfa34e21
-- title:
--   P2 M Global Theory Loc Langlands Meas Model nabs pos  bf70b1701fe8: P2 M Global Theory Loc Langlands Meas Model nabs pos  bf70b1701fe8
-- statement:
--   The P2 M Global Theory Loc Langlands Meas Model nabs pos  bf70b1701fe8 construction uses the P2 M Global Theory Loc Langlands Meas Model nabs pos  bf70b1701fe8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsOfLocalLanglands.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsOfLocalLanglands.lean#L24-L25

import Mathlib
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EpsMeasFamily
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ}

theorem P2M_GlobalTheory_LocLanglands_MeasModel_nabs_pos__bf70b1701fe8 (x : kˣ) : 0 < nabs k x := by sorry

alias «GlobalTheory».«LocLanglands».«MeasModel».«nabs_pos'» := P2M_GlobalTheory_LocLanglands_MeasModel_nabs_pos__bf70b1701fe8
