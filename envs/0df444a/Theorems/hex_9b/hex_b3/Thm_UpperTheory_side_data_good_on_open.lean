-- Prove2me | Theorems.hex_9b.hex_b3.Thm_UpperTheory_side_data_good_on_open
-- name    : UpperTheory.side_data_good_on_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:51.680948+00:00
-- url     : https://prove2.me/theorems/9bb33ebe-21f5-530f-bfaa-0923c341875f
-- title:
--   Upper Theory: side data good on open
-- statement:
--   The Upper Theory construction uses the side data good on open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SideDataGoodOnOpen.lean#L87-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SideDataGoodOnOpen.lean#L87-L185

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicArithmetic_DivisorFrames_CramerMatrixBlockTriangularFactor
import Definitions.hex_1d.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_ColMinorMulTriangular
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegularStatement
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMapGenericPointSpecializesStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_e3.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_SideDataGoodOnOpen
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

theorem UpperTheory.side_data_good_on_open :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (W : Y.X.Opens) (p : ℕ) (J : Type) (U : J → V.X.Opens) (n r : ℕ) (X : J → Matrix (Fin n) (Fin r) V.G.functionField) (T : Y.X → Matrix (Fin r) (Fin r) Y.Fn) (f : Fin r → Y.X → Y.Fn) (l : Fin r → PtFn Y), p.Prime → genericPoint Y.X ∈ W → SideData V W p U X T f l → ∀ (a : J) (U' : V.X.Opens) (σ : Fin r → Fin n) (x : V.X), x ∈ U' → U' ≤ U a → GoodOn V W p U' (X a) T σ → ∃ (M : Matrix (Fin n) (Fin r) V.X.functionField) (c : Fin r → V.G.functionFieldˣ), FrameOn V W p U' (X a) T f l M c σ := by sorry
