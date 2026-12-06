-- Prove2me | Theorems.hex_d2.hex_96.Thm_GlobalTheory_RootsSplitTest_zSplits_of
-- name    : GlobalTheory.RootsSplitTest.zSplits_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:18:43.532679+00:00
-- url     : https://prove2.me/theorems/d2964f0f-05b1-5910-a685-3707a649f9d4
-- title:
--   Roots Split Test: z Splits of
-- statement:
--   The Roots Split Test construction uses the z Splits of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/PowSqEqOneOfKilledBy.lean#L49-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/PowSqEqOneOfKilledBy.lean#L49-L67

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SplittingOfRoots
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_d8.hex_3e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PowSqEqOneOfKilledBy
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
open GlobalTheory GlobalTheory.RootsSplitTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField
open Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.SplittingOfRoots
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)

theorem GlobalTheory.RootsSplitTest.zSplits_of (hL : Laws)
    (hs : ∀ (S : Type) [CommRing S] (x0 : Sp S ⟶ Xo.X) (n : ℕ) (Λ : GenLat E n) (N : ℕ), Λ.Unimod → Λ.LevOK N l.M →
      ∃ (B : Type) (_ : CommRing B) (φ : S →+* B)
        (z : Fin (Λ.zCard N (Dw.p + Dw.q)) → Fin n → (ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G)),
        φ.FaithfullyFlat ∧ (∀ i, InZh Xo Λ N (z i)) ∧ GeoInj Xo (spMap φ ≫ x0) z)
    (hf : ∀ (n : ℕ) (Λ : GenLat E n) (N : ℕ), Λ.Unimod → Λ.LevOK N l.M → ∀ (k : Type) [Field k] (x : Sp k ⟶ Xo.X)
      (w : Fin (Λ.zCard N (Dw.p + Dw.q)) → Fin n → (ptO Xo x ⟶ Xo.univ.t.G)),
      (∀ i, InZh Xo Λ N (w i)) → GeoInj Xo x w → ∀ a, InZh Xo Λ N a → ∃ i, w i = a) : ZSplits Xo c := by sorry
