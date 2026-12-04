-- Prove2me | Theorems.hex_a0.hex_90.Thm_GlobalTheory_HeightCounting_LabConjModel_mem_placesOver_of_isConjPl
-- name    : GlobalTheory.HeightCounting.LabConjModel.mem_placesOver_of_isConjPl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:17.39381+00:00
-- url     : https://prove2.me/theorems/a09026f2-4519-5d96-bc6d-73a3235a04de
-- title:
--   Lab Conj Model: mem places Over of is Conj Pl
-- statement:
--   The Lab Conj Model construction uses the mem places Over of is Conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPlacesOverOfIsConjPl.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPlacesOverOfIsConjPl.lean#L70-L73

import Mathlib
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
import Definitions.hex_f6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPlacesOverOfIsConjPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.LabConjModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne Pointwise
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}

theorem GlobalTheory.HeightCounting.LabConjModel.mem_placesOver_of_isConjPl {w₀ w : PlE H} (h : IsConjPl H w₀ w) {p : ℕ} (hp : w₀ ∈ placesOver H.E p) :
    w ∈ placesOver H.E p := by sorry
