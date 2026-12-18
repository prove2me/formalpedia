-- Prove2me | Theorems.hex_98.hex_b9.Thm_GlobalTheory_Svd_jointsAt_all_std
-- name    : GlobalTheory.Svd.jointsAt_all_std
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:43:00.437999+00:00
-- url     : https://prove2.me/theorems/98b9102a-6196-57c2-ba6a-8d969e22b3ac
-- title:
--   Svd: joints At all std
-- statement:
--   The Svd construction uses the joints At all std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointsAtAllStd.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointsAtAllStd.lean#L11-L28

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_47.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerTie
import Definitions.hex_10.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelRelationTrueColumnsJointsAllTuplesStatement
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChiDValuesAndCcTop
import Definitions.hex_7a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointsAtAllStd
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.Svd.jointsAt_all_std : ∀ (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt) (O : Obj (w.D Z)), Part w Z (ofObj O) → G.LatTied O.gatT O.Gx O.Gy → (∃ t : KerEntTied O.ex, ∀ μ, GlobalTheory.TwV.JointsAt t μ) ∧ ∀ u, O.ex.tw.e0 u (w.D Z).what₂.mu0 = O.ex.tw.eMu0 u 0 (Nat.zero_le _) := by sorry
