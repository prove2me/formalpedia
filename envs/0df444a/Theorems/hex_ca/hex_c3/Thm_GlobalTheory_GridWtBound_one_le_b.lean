-- Prove2me | Theorems.hex_ca.hex_c3.Thm_GlobalTheory_GridWtBound_one_le_b
-- name    : GlobalTheory.GridWtBound.one_le_b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:49:16.777566+00:00
-- url     : https://prove2.me/theorems/cac3ccd8-5ed6-50de-abc6-b1a2c4f3e4a3
-- title:
--   Grid Wt Bound: one le b
-- statement:
--   The Grid Wt Bound construction uses the one le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatWDualWtOfLe.lean#L157-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatWDualWtOfLe.lean#L157-L163

import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDlNonneg
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_28.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteKernelNodeRankLeTotalRank
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatWDualWtOfLe
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SignedHC
open GlobalTheory GlobalTheory.GridWtBound

theorem GlobalTheory.GridWtBound.one_le_b {D : D7} (large₂ : SizeData₂ D) (hs : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows large₂) : (1 : ℝ) ≤ large₂.sc.b := by sorry
