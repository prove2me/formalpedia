-- Prove2me | Theorems.hex_d3.hex_84.Thm_GlobalTheory_CellEtale_etale_of_isOpenImmersion_spec
-- name    : GlobalTheory.CellEtale.etale_of_isOpenImmersion_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:50:35.919728+00:00
-- url     : https://prove2.me/theorems/d384d0a2-b3f2-53b0-bc71-529f58e3fd88
-- title:
--   Cell Etale: etale of is Open Immersion spec
-- statement:
--   The Cell Etale construction uses the etale of is Open Immersion spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleBigCellCoordinatesFlagSpace.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleBigCellCoordinatesFlagSpace.lean#L26-L29

import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnected
import Definitions.hex_36.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeBotOfNotMem
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionSpecOfQuasiFiniteOfNormalStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteBigCellToBaseProdAffineSpaceStatement
import Definitions.hex_03.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenImmersionBigCellBaseAffineCoordsStatement
import Definitions.hex_f1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleBigCellCoordinatesFlagSpace
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CellEtale

theorem GlobalTheory.CellEtale.etale_of_isOpenImmersion_spec {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (h : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))) : φ.Etale := by sorry
