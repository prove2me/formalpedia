-- Prove2me | Theorems.hex_6f.hex_65.Thm_GlobalTheory_UnitU_mul_apply_of_uni
-- name    : GlobalTheory.UnitU.mul_apply_of_uni
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T20:49:45.197345+00:00
-- url     : https://prove2.me/theorems/6f656fe4-89df-5420-bcb4-380d92205f59
-- title:
--   Unit U: mul apply of uni
-- statement:
--   The Unit U construction uses the mul apply of uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsMulRightInvariantOfFundamentalDomain.lean#L129-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsMulRightInvariantOfFundamentalDomain.lean#L129-L140

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}

theorem GlobalTheory.UnitU.mul_apply_of_uni (δ : Matrix (Fin ρ) (Fin ρ) D.host.E) {u : Matrix (Fin ρ) (Fin ρ) (AE D)} (hu : u ∈ uniSet D ρ)
    (i j : Fin ρ) : (rat δ * u) i j = incA D (δ i j) + ∑ l : Fin ρ, if l < j then incA D (δ i l) * u l j else 0 := by sorry
