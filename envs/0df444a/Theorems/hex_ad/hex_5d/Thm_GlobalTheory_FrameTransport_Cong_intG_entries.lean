-- Prove2me | Theorems.hex_ad.hex_5d.Thm_GlobalTheory_FrameTransport_Cong_intG_entries
-- name    : GlobalTheory.FrameTransport.Cong.intG_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:41.582363+00:00
-- url     : https://prove2.me/theorems/ad5d19de-5249-567b-a38d-4a22c8458730
-- title:
--   Cong: int G entries
-- statement:
--   The Cong construction uses the int G entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameConjugatePrincipalCongruenceMemLatticeCongr.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameConjugatePrincipalCongruenceMemLatticeCongr.lean#L33-L56

import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_36.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleModelsIsoMemIntegralOfOhEStatement
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedColumnLatticeIntegralFrameCoordsStatement
import Definitions.hex_a3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMulVecCompletedIdealMemCompletedIdealLatticStatement
import Definitions.hex_d4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeMapIdealMulTransportStatement
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjugatePrincipalCongruenceMemLatticeCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory.FrameTransport
noncomputable section
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.FrameTransport GlobalTheory.FrameTransport.Cong
variable {D : D7}

theorem GlobalTheory.FrameTransport.Cong.intG_entries {n : ℕ} (k : StandardLatticesGL3.GA D n) (hk : k ∈ GlobalTheory.NormSum.intG D n) : StandardLatticesGL3.IntG D k.1 := by sorry
