-- Prove2me | Theorems.hex_a1.hex_f0.Thm_GlobalTheory_UnitaryBC_continuous_of_right_invariant_open
-- name    : GlobalTheory.UnitaryBC.continuous_of_right_invariant_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:06.761487+00:00
-- url     : https://prove2.me/theorems/a1f0afb8-4667-52f7-a2d4-9af7eea3b74c
-- title:
--   Unitary BC: continuous of right invariant open
-- statement:
--   The Unitary BC construction uses the continuous of right invariant open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDefiniteUnitaryFunctionPolynomialMulSmooth.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDefiniteUnitaryFunctionPolynomialMulSmooth.lean#L10-L15

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_03.hex_66.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplitStatement
import Definitions.hex_3b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryCoordinateAlgebraDenseStatement
import Definitions.hex_14.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDefiniteUnitaryFunctionPolynomialMulSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC

theorem GlobalTheory.UnitaryBC.continuous_of_right_invariant_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (e : G → ℂ) (V : Subgroup G) (hV : IsOpen (V : Set G)) (h : ∀ u ∈ V, ∀ g, e (g * u) = e g) :
    Continuous e := by sorry
