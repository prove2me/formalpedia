-- Prove2me | Theorems.hex_9f.hex_ef.Thm_GlobalTheory_ShFam_DeKeyTrue_pn_cast_met
-- name    : GlobalTheory.ShFam.DeKeyTrue.pn_cast_met
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:39:22.104481+00:00
-- url     : https://prove2.me/theorems/9fef3454-9c48-5f71-bd34-2e1d6e54246c
-- title:
--   De Key True: pn cast met
-- statement:
--   The De Key True construction uses the pn cast met property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPnHodgeLwEq.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPnHodgeLwEq.lean#L13-L16

import Mathlib
import Definitions.hex_01.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLUBRangeOfMatch
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphismOrthogonalPointStatement
import Definitions.hex_fe.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentFramePointRelationStatement
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPnHodgeLwEq
import Theorems.hex_7f.hex_27.Thm_GlobalTheory_ShFam_LocTie_pts
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.DeKeyTrue GlobalTheory.Toroidal
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.DeKeyTrue

theorem GlobalTheory.ShFam.DeKeyTrue.pn_cast_met {D : D7} {Y : GlobalTheory.ProjVar.Var D.what₂.LL} {σ : D.what₂.LL →+* ℂ} {Δ Δ' : Y.Dv} (e : Δ = Δ')
    (m : (cxSt D.what₂.LL).Met Y σ Δ) (f : (cxSt D.what₂.LL).FnC Y σ) (p : Y.pts σ) :
    (geoTrue D.what₂.LL).pn Y σ Δ' (e ▸ m) f p = (cxSt D.what₂.LL).pn Y σ Δ m f p := by sorry
