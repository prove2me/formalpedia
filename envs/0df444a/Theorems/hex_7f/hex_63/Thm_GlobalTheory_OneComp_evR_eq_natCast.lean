-- Prove2me | Theorems.hex_7f.hex_63.Thm_GlobalTheory_OneComp_evR_eq_natCast
-- name    : GlobalTheory.OneComp.evR_eq_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:47:49.588479+00:00
-- url     : https://prove2.me/theorems/7f6340f7-dce0-5dff-8769-04a6da919487
-- title:
--   One Comp: ev R eq nat Cast
-- statement:
--   The One Comp construction uses the ev R eq nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsComponentOfModelCharts.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsComponentOfModelCharts.lean#L23-L36

import Mathlib
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FlagChartsCoverFramedFieldPoints
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_8d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsComponentOfModelCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.OneComp
open GlobalTheory.CompModel GlobalTheory.SupGeneric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.OneComp.evR_eq_natCast (hL : EvLaws Xo c) {h : GenFrEx Xo c} {χ : Rul Xo c} (hχ : χ ∈ sec Xo c 0 0) (C : FChart h)
    {L : Type} [Field L] [Algebra c.F L] (ψ : C.R →ₐ[c.F] L) {z w : FrPt Xo c L} {t : Ix Dw → Lˣ}
    (hz : FrMap ψ C.y z) (hb : FrBor t z w) (n : ℕ) (hn : evC h C.Z χ = n) : evR Xo c χ w = n := by sorry
