-- Prove2me | Theorems.hex_75.hex_df.Thm_GlobalTheory_TwV_Xc_AwayInd_away_of_pos_pair
-- name    : GlobalTheory.TwV.Xc.AwayInd.away_of_pos_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:51:53.295209+00:00
-- url     : https://prove2.me/theorems/75dfb680-8882-510a-b34c-8f391f3e3e4c
-- title:
--   Away Ind: away of pos pair
-- statement:
--   The Away Ind construction uses the away of pos pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteAwayOfPositivePair.lean#L21-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteAwayOfPositivePair.lean#L21-L73

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_f1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPrimeUnderFirstFactorAtPlaceOverPStatement
import Definitions.hex_c2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeNotStable
import Definitions.hex_8b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhereStatement
import Definitions.hex_27.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationInverseHalfDifferentEqOneUnramifiedStatement
import Definitions.hex_5c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VEqKZeroOfNormOne
import Definitions.hex_0e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteScalarsAgreeAwayFromPlaceStatement
import Definitions.hex_af.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReaderLevelBadPrimesCoprimeResidueCharStatement
import Definitions.hex_76.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOffPrimeKernelLatticesOfAgreeAwayStatement
import Definitions.hex_31.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleFrameMatricesEqOfSameComponentStatement
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoUnitsAtPlaceUniformizingIdeleStatement
import Definitions.hex_2f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedDatumEqOfLatticeTuplesAgreeAwayStatement
import Definitions.hex_0f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteAwayOfPositivePair
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.AwayInd
set_option maxHeartbeats 4000000

theorem GlobalTheory.TwV.Xc.AwayInd.away_of_pos_pair : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    KIn t → S.Pos → S.Pair → S.Away) := by sorry
