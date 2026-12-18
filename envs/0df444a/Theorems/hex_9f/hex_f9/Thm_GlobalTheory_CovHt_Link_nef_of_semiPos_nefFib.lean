-- Prove2me | Theorems.hex_9f.hex_f9.Thm_GlobalTheory_CovHt_Link_nef_of_semiPos_nefFib
-- name    : GlobalTheory.CovHt.Link.nef_of_semiPos_nefFib
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:33:46.145137+00:00
-- url     : https://prove2.me/theorems/9ff980a5-30fa-5378-b283-afaaefecc3f6
-- title:
--   Link: nef of semi Pos nef Fib
-- statement:
--   The Link construction uses the nef of semi Pos nef Fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOfSemipositiveFibrewise.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOfSemipositiveFibrewise.lean#L55-L59

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_17.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteCurveArithModelClosureStatement
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveModelRationalDegreeStatement
import Definitions.hex_3a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerCharLineBundleFibreModpEqRatProjectiveStatement
import Definitions.hex_99.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSurfaceFibreIsProjOverZmodDimLeOneStatement
import Definitions.hex_5a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeNonnegOfCurveDegreeNonnegOverZmodStatement
import Definitions.hex_68.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveDegreeNonnegZmodFibreOfNefOnFiniteFieldFibrStatement
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOfSemipositiveFibrewise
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
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier
  GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CechPic
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)

theorem GlobalTheory.CovHt.Link.nef_of_semiPos_nefFib : Hypotheses2 → HypothesesH → ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F)
    (Y : Var F) (M : Adl C Y), M.SemiPos → M.NefFib → Y.nef M.D := by sorry
