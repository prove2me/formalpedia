-- Prove2me | Theorems.hex_c5.hex_7b.Thm_GlobalTheory_ZH_TorsionVanish_form_vanishes_of_torsion
-- name    : GlobalTheory.ZH.TorsionVanish.form_vanishes_of_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:28:36.323329+00:00
-- url     : https://prove2.me/theorems/c57bf715-3932-523d-93f3-1a1d7e24a45d
-- title:
--   Torsion Vanish: form vanishes of torsion
-- statement:
--   The Torsion Vanish construction uses the form vanishes of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/FormVanishesOfTorsionTorusExtension.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/FormVanishesOfTorsionTorusExtension.lean#L15-L52

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_b4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFormSec
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Definitions.hex_3e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PartVanishesOnTorusTorsionFourierStatement
import Definitions.hex_cc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureEqZeroOfVanishingOnTorsion
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FormVanishesOfTorsionTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsionVanish

theorem GlobalTheory.ZH.TorsionVanish.form_vanishes_of_torsion : Out.Laws → Out.Laws2 → (∀ (k : Type) [Field k] [IsAlgClosed k] (Φ : FibPre k) (g N N' : ℕ) (q : QuadraticMap ℤ Φ.E.X ℝ) (J : Type) [Fintype J] (cls : J → Φ.E.X) (F : J → (Φ.H 1).Sec) (π : Φ.Pol N), Big g N N' → Φ.Good N q cls F → π.PB.g + Module.finrank ℤ Φ.E.X = g → (N' : k) ≠ 0 → ∀ (d : ℕ) (Pf : MvPolynomial J k), d ≤ N ^ g * g.factorial → Pf.IsHomogeneous d → (∀ x : Φ.Pt, x ^ N' = 1 → ∃ v, Crd (Φ.H 1) F x.left v ∧ MvPolynomial.eval v Pf = 0) → ∀ v ∈ cone Φ.G.hom (Φ.H 1) F, MvPolynomial.eval v Pf = 0) := by sorry
