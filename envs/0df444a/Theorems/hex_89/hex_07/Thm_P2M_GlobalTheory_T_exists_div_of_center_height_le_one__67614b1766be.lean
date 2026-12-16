-- Prove2me | Theorems.hex_89.hex_07.Thm_P2M_GlobalTheory_T_exists_div_of_center_height_le_one__67614b1766be
-- name    : P2M_GlobalTheory_T_exists_div_of_center_height_le_one__67614b1766be
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:08:44.10619+00:00
-- url     : https://prove2.me/theorems/89079c7e-1934-56d1-b21e-1a3bdc137798
-- title:
--   P2 M Global Theory T exists div of center height le one  67614b1766be: P2 M Global Theory T exists div of center height le one  67614b1766be
-- statement:
--   The P2 M Global Theory T exists div of center height le one  67614b1766be construction uses the P2 M Global Theory T exists div of center height le one  67614b1766be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDivOfCenterHeightLeOneStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDivOfCenterHeightLeOneStatement.lean#L12-L13

import Mathlib
import Definitions.hex_a2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivOfCenterHeightLeOne
import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_5e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivOfCenterHeightLeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open Polynomial
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_div_of_center_height_le_one__67614b1766be : ∀ (K : Type) [Field K] (R : Subring K) [IsNoetherianRing R] [IsIntegrallyClosed R] [IsFractionRing R K] (E : ValuationSubring K), R ≤ E.toSubring → (∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → (∀ r ∈ p, (r : K) ∈ E.nonunits) → ∀ r : R, (r : K) ∈ E.nonunits → r ∈ p) → ∀ e ∈ E, ∃ a ∈ R, ∃ s ∈ R, s⁻¹ ∈ E ∧ e = a / s := by sorry

alias «GlobalTheory».«T».«exists_div_of_center_height_le_one'» := P2M_GlobalTheory_T_exists_div_of_center_height_le_one__67614b1766be
