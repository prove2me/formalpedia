-- Prove2me | Theorems.hex_5b.hex_25.Thm_GlobalTheory_ChainPts_FrameTan_isTanAtG_frame_bc
-- name    : GlobalTheory.ChainPts.FrameTan.isTanAtG_frame_bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:52.158413+00:00
-- url     : https://prove2.me/theorems/5b25fa53-e8c2-56f0-9220-7c334a20eb86
-- title:
--   Frame Tan: is Tan At G frame bc
-- statement:
--   The Frame Tan construction uses the is Tan At G frame bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentOfChartFrame.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentOfChartFrame.lean#L11-L16

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiagProperPart
import Definitions.hex_30.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentOfChartFrame
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.FrameTan

theorem GlobalTheory.ChainPts.FrameTan.isTanAtG_frame_bc : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} (Z : LocM.Mdl Y i₀) (a : Fin Z.m) (k : Type) [CommRing k] (φ : Γ(Z.X, (Z.U a).1) →+* k) (y : Sp k ⟶ Z.X), spMap φ ≫ Z.chart a = y → ∀ x : Letter Dw, IsTanAtG (Y Z.i).t (y ≫ Z.π) ((Z.fr a).bc φ x.1 x.2) := by sorry
