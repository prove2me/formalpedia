-- Prove2me | Theorems.hex_8a.hex_88.Thm_GlobalTheory_GroupBplus_Aff_Descent_baseChangeMap_injective
-- name    : GlobalTheory.GroupBplus.Aff.Descent.baseChangeMap_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:59.278044+00:00
-- url     : https://prove2.me/theorems/8a88eb56-015b-5e9d-8ffd-e91f63375b46
-- title:
--   Descent: base Change Map injective
-- statement:
--   The Descent construction uses the base Change Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelPDivisiblePropertiesExtend.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelPDivisiblePropertiesExtend.lean#L17-L27

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelPDivisiblePropertiesExtend
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.Descent
variable {p : ℕ} {R K : Type} [CommRing R] [CommRing K] [Algebra R K]

theorem GlobalTheory.GroupBplus.Aff.Descent.baseChangeMap_injective (hi : Function.Injective (algebraMap R K)) {G H : PDivGroup p R} {f g : G ⟶ H}
    (h : PDivGroup.baseChangeMap K f = PDivGroup.baseChangeMap K g) : f = g := by sorry
