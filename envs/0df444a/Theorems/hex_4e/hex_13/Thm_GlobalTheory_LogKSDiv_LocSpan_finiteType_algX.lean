-- Prove2me | Theorems.hex_4e.hex_13.Thm_GlobalTheory_LogKSDiv_LocSpan_finiteType_algX
-- name    : GlobalTheory.LogKSDiv.LocSpan.finiteType_algX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T17:04:20.844027+00:00
-- url     : https://prove2.me/theorems/4e1313f8-d165-5f18-bc69-140e4ae47b85
-- title:
--   Loc Span: finite Type alg X
-- statement:
--   The Loc Span construction uses the finite Type alg X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanLogDerGerms.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanLogDerGerms.lean#L131-L137

import Definitions.hex_d9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapCompStalkAlg
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanLogDerGerms
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.LocSpan
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.LogKSDiv.LocSpan.finiteType_algX (TF : TorFlag Xo c) (U : TF.Y.X.affineOpens) : (algX TF.Y.s U.1).FiniteType := by sorry
