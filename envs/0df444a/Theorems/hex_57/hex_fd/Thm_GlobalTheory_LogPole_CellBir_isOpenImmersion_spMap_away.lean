-- Prove2me | Theorems.hex_57.hex_fd.Thm_GlobalTheory_LogPole_CellBir_isOpenImmersion_spMap_away
-- name    : GlobalTheory.LogPole.CellBir.isOpenImmersion_spMap_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:51:27.170866+00:00
-- url     : https://prove2.me/theorems/57fd04ff-739a-5a93-b570-02e82144bb7e
-- title:
--   Cell Bir: is Open Immersion sp Map away
-- statement:
--   The Cell Bir construction uses the is Open Immersion sp Map away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenImmersionBigCellBaseAffineCoords.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenImmersionBigCellBaseAffineCoords.lean#L27-L28

import Mathlib
import Definitions.hex_d0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellPointEqOfBaseAndCellCoordinatesEqStatement
import Definitions.hex_bb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellPointBasicOpenAffineSpaceCoordsStatement
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenImmersionBigCellBaseAffineCoords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LogPole GlobalTheory.LogPole.CellBir

theorem GlobalTheory.LogPole.CellBir.isOpenImmersion_spMap_away {R : Type} [CommRing R] (g : R) :
    IsOpenImmersion (spMap (algebraMap R (Localization.Away g))) := by sorry
