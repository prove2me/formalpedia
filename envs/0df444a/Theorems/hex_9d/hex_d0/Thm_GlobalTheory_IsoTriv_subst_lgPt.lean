-- Prove2me | Theorems.hex_9d.hex_d0.Thm_GlobalTheory_IsoTriv_subst_lgPt
-- name    : GlobalTheory.IsoTriv.subst_lgPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:22:45.825533+00:00
-- url     : https://prove2.me/theorems/9dd0e1e4-da93-54ad-8c94-22ae83eb2cba
-- title:
--   Iso Triv: subst lg Pt
-- statement:
--   The Iso Triv construction uses the subst lg Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvIsIntMapMap.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvIsIntMapMap.lean#L77-L80

import Mathlib
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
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
open GlobalTheory GlobalTheory.IsoTriv
open NumberField IsDedekindDomain MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.LawLog GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns
open ReciprocityTheory.ChartRestriction.G.TB (dAct)
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ} {σ : Type}
variable (G : LogFGL v d)

theorem GlobalTheory.IsoTriv.subst_lgPt {τ : Type} {t : σ → MvPowerSeries τ C} (ht : HasSubst t) {x : Fin d → MvPowerSeries σ C}
    (hx : ∀ i, constantCoeff (x i) = 0) (i : Fin d) :
    subst t (lgPt G x i) = lgPt G (fun e => subst t (x e)) i := by sorry
