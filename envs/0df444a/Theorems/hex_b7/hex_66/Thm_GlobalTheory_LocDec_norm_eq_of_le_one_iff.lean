-- Prove2me | Theorems.hex_b7.hex_66.Thm_GlobalTheory_LocDec_norm_eq_of_le_one_iff
-- name    : GlobalTheory.LocDec.norm_eq_of_le_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:08:57.695667+00:00
-- url     : https://prove2.me/theorems/b766d7e2-244e-5ae1-911f-2fd54ff61a76
-- title:
--   Loc Dec: norm eq of le one iff
-- statement:
--   The Loc Dec construction uses the norm eq of le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecompositionGroupLocalGaloisIso.lean#L127-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecompositionGroupLocalGaloisIso.lean#L127-L148

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocDec
open GlobalTheory.LocDict

theorem GlobalTheory.LocDec.norm_eq_of_le_one_iff {Ω L : Type} [Field Ω] [NormedField L] (j j' : Ω →+* L)
    (h : ∀ x, ‖j x‖ ≤ 1 ↔ ‖j' x‖ ≤ 1) (x₀ : Ω) (h₀ : ‖j' x₀‖ = ‖j x₀‖) (h₁ : 0 < ‖j x₀‖)
    (h₂ : ‖j x₀‖ < 1) (x : Ω) : ‖j' x‖ = ‖j x‖ := by sorry
