-- Prove2me | Theorems.hex_d1.hex_ef.Thm_GlobalTheory_LocLanglands_CuspModel_segDual_ofChar
-- name    : GlobalTheory.LocLanglands.CuspModel.segDual_ofChar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:23:38.315424+00:00
-- url     : https://prove2.me/theorems/d1ef8dd0-ca56-545d-869c-fc50c8ff293e
-- title:
--   Cusp Model: seg Dual of Char
-- statement:
--   The Cusp Model construction uses the seg Dual of Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspLawsOfLawsLit.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspLawsOfLawsLit.lean#L43-L49

import Mathlib
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HasPairGammaZeroIff
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLawsOfLawsLit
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
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.CuspModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocLanglands.CuspModel.segDual_ofChar (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) (hχ' : IsSmoothChar χ⁻¹) (l : ℕ) (hl : 0 < l) :
    SegDual (Segment.ofChar χ hχ l hl) ((Segment.ofChar χ⁻¹ hχ' l hl).nu (1 - (l : ℂ))) := by sorry
