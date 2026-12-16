-- Prove2me | Theorems.hex_b5.hex_3f.Thm_GlobalTheory_spec_map_field_cancel
-- name    : GlobalTheory.spec_map_field_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:40:54.281491+00:00
-- url     : https://prove2.me/theorems/b53f1677-4227-593f-ad2c-29c25d045c56
-- title:
--   Global Theory: spec map field cancel
-- statement:
--   The Global Theory construction uses the spec map field cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpecMapFieldCancel.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpecMapFieldCancel.lean#L9-L29

import Mathlib
import Definitions.hex_cb.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeffSpecAlgebraMapOfNeg
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecMapFieldCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)

theorem GlobalTheory.spec_map_field_cancel {K C : Type} [Field K] [Field C] (gam : K →+* C) {X : Scheme} (y y' : Sp K ⟶ X)
    (h : spMap gam ≫ y = spMap gam ≫ y') : y = y' := by sorry
