-- Prove2me | Theorems.hex_83.hex_5a.Thm_UpperTheory_side_data_nonunit_on_chart
-- name    : UpperTheory.side_data_nonunit_on_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:35.983551+00:00
-- url     : https://prove2.me/theorems/835af418-ae4c-5f1e-b97f-7cb2c46945f5
-- title:
--   Upper Theory: side data nonunit on chart
-- statement:
--   The Upper Theory construction uses the side data nonunit on chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SideDataNonunitOnChart.lean#L232-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SideDataNonunitOnChart.lean#L232-L298

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_1d.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_ColMinorMulTriangular
import Definitions.hex_cc.hex_0f.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsRowsAttainingMinorValues
import Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationRegularFunctionAtPoint
import Definitions.hex_dc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesModPGenericOpen
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Definitions.hex_4b.hex_1a.Def_Development_AutomorphicArithmetic_DivisorFrames_SideDataNonunitOnChart
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
open UpperTheory.NonarchimedeanMinorValuations GlobalTheory.TrueGeo.SmallSec

theorem UpperTheory.side_data_nonunit_on_chart :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (W : Y.X.Opens) (p : ℕ) (J : Type) (U : J → V.X.Opens) (n r : ℕ) (X : J → Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn) (f : Fin r → Y.X → Y.Fn) (l : Fin r → PtFn Y), p.Prime → genericPoint Y.X ∈ W → SideData V W p U X T f l → (∀ i, PowRead V p (f i) (l i)) → ∀ (a : J) (x : V.X), x ∈ U a → ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ (U' : V.X.Opens) (σ : Fin r → Fin n), x ∈ U' ∧ U' ≤ U a ∧ GoodOn V W p U' (X a) T σ := by sorry
