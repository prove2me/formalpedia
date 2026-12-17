-- Prove2me | Theorems.hex_98.hex_2b.Thm_GlobalTheory_HTLine_base_eq
-- name    : GlobalTheory.HTLine.base_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:01:20.46789+00:00
-- url     : https://prove2.me/theorems/982b218a-dc58-5b44-a608-12e1fa08d94a
-- title:
--   HTLine: base eq
-- statement:
--   The HTLine construction uses the base eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralFrameValuationBound.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralFrameValuationBound.lean#L87-L95

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_35.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFrameValuationBound
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_FamSpan_base_eq
import Theorems.hex_7f.hex_48.Thm_GlobalTheory_GroupGlue_base_eq
import Theorems.hex_bf.hex_16.Thm_GlobalTheory_PhiPull_base_eq
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_e9.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_base_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv actR)
open GlobalTheory GlobalTheory.HTLine
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HTLine.base_eq {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
    {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
    (Z : Mdl Y i₀) {U : Z.X.Opens} (hU : IsAffineOpen U) {b : Z.i.c.V W →+* Γ(Z.X, U)} (hb : hU.fromSpec ≫ Z.s = spMap b)
    {k : Type} [Field k] {φ : Γ(Z.X, U) →+* k} {a' : Fin Z.m} {φ' : Γ(Z.X, (Z.U a').1) →+* k}
    (h : spMap φ' ≫ Z.chart a' = spMap φ ≫ hU.fromSpec) (y : Z.i.c.V W) : φ (b y) = φ' (Z.alg a' y.1) := by sorry
