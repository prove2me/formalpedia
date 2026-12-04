-- Prove2me | Theorems.hex_96.hex_f4.Thm_GlobalTheory_CoefDuty_Model_heckePol_map
-- name    : GlobalTheory.CoefDuty.Model.heckePol_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:46:46.596489+00:00
-- url     : https://prove2.me/theorems/96f4135a-4da1-53ce-8da6-9ffcf3871e60
-- title:
--   Model: hecke Pol map
-- statement:
--   The Model construction uses the hecke Pol map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L69-L77

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N₀ N₁ N₂ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁} {A₂ : NAut N₂} {i₀ : N₀.Loc} {i₁ : N₁.Loc} {i₂ : N₂.Loc}

theorem GlobalTheory.CoefDuty.Model.heckePol_map (a : LocExt N₀ N₁ A₀ A₁ i₀ i₁) (x : N₁.X i₁) (w : PlE H) (hw : SplitOut N₁ i₁ w) :
    heckePol N₁ i₁ x w = (heckePol N₀ i₀ (a.e x) w).map a.φ := by sorry
