-- Prove2me | Theorems.hex_77.hex_51.Thm_GlobalTheory_RowBplus_pairVec_right
-- name    : GlobalTheory.RowBplus.pairVec_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:19.550818+00:00
-- url     : https://prove2.me/theorems/7751931e-7a8e-54a0-b94d-6af918de8f30
-- title:
--   Row Bplus: pair Vec right
-- statement:
--   The Row Bplus construction uses the pair Vec right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodCorankConvergesColumn.lean#L103-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodCorankConvergesColumn.lean#L103-L108

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_c3.hex_84.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPlusSubgroup_mem_cols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowBplus
open GlobalTheory.Per GlobalTheory.Per.Inhab
open scoped Pointwise
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols levPlus mem_cols)
variable {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (θ : InfFam D)

theorem GlobalTheory.RowBplus.pairVec_right (ξ : Module.Dual ℂ (coefPlus G θ).W) {Ψ : Bridge.Gf (G.V (.top 0)) → (coefPlus G θ).W}
    (hΨ : Ψ ∈ Cols G θ) {k : GA D (G.V (.top 0))} (hk : k ∈ (G.Kplus).comap (Lev.finE (G.V (.top 0))))
    (hkf : k ∈ GfC (G.V (.top 0))) (g : GA D (G.V (.top 0))) :
    pairVec (coefPlus G θ) ξ Ψ (g * k) = pairVec (coefPlus G θ) ξ Ψ g := by sorry
