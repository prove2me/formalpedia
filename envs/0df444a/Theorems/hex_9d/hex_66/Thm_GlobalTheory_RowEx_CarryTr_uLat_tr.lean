-- Prove2me | Theorems.hex_9d.hex_66.Thm_GlobalTheory_RowEx_CarryTr_uLat_tr
-- name    : GlobalTheory.RowEx.CarryTr.uLat_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:50:42.273342+00:00
-- url     : https://prove2.me/theorems/9d666919-e3f8-58e4-9c24-12faf3d035cf
-- title:
--   Carry Tr: u Lat tr
-- statement:
--   The Carry Tr construction uses the u Lat tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CarrySecond.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CarrySecond.lean#L49-L56

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_61.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CarrySecond
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
noncomputable section
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.CarryTr
open GlobalTheory.Mem
open Matrix

theorem GlobalTheory.RowEx.CarryTr.uLat_tr {D : D7} {V V' : HSp D} (e : V' = V) {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin V'.rank → D.host.E)} (hΛ : HEq Λ' Λ) {f : GL (Fin V.rank) D.host.E}
    {f' : GL (Fin V'.rank) D.host.E} (hf : HEq f' f) {u : GfC V} {u' : GfC V'} (hu : HEq u' u)
    (h : ∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat f) ↔
      (Formalism.IndefR.Lev.finE V u.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) :
    ∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat f') ↔
      (Formalism.IndefR.Lev.finE V' u'.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ' := by sorry
