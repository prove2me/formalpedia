-- Prove2me | Theorems.hex_d4.hex_e5.Thm_PositivityTheory_HtPt_Cb_lin_act_nat
-- name    : PositivityTheory.HtPt.Cb.lin_act_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:07:18.181753+00:00
-- url     : https://prove2.me/theorems/d4e56541-746d-5928-aa9b-ed9b20448fbf
-- title:
--   Cb: lin act nat
-- statement:
--   The Cb construction uses the lin act nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L216-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L216-L219

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}
variable {G : FGLaw R d} {O : Type} [CommRing O] (A : OAct O G)

theorem PositivityTheory.HtPt.Cb.lin_act_nat (k : ℕ) : lin (A.act (k : O)) 1 = k • (1 : Matrix (Fin d) (Fin d) R) := by sorry
