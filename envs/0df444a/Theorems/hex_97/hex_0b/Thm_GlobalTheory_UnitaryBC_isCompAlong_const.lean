-- Prove2me | Theorems.hex_97.hex_0b.Thm_GlobalTheory_UnitaryBC_isCompAlong_const
-- name    : GlobalTheory.UnitaryBC.isCompAlong_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:09.76831+00:00
-- url     : https://prove2.me/theorems/970bdc76-74d3-5533-a697-25e125f1f009
-- title:
--   Unitary BC: is Comp Along const
-- statement:
--   The Unitary BC construction uses the is Comp Along const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivLocProdTriv.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivLocProdTriv.lean#L96-L108

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_9b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotHasParamOfSubsingleton
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.UnitaryBC.isCompAlong_const {n : ℕ} (Gv : Subgroup (UA E n)) {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W]
    (p : Gv →* H) {σ : Representation ℂ H W} (φ : (Representation.trivial ℂ H ℂ).Equiv σ) :
    IsCompAlong (Submodule.span ℂ {(fun _ => 1 : UA E n → ℂ)}) Gv p σ := by sorry
