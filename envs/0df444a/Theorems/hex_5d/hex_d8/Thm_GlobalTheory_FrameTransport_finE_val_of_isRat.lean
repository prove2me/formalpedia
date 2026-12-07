-- Prove2me | Theorems.hex_5d.hex_d8.Thm_GlobalTheory_FrameTransport_finE_val_of_isRat
-- name    : GlobalTheory.FrameTransport.finE_val_of_isRat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:59.54432+00:00
-- url     : https://prove2.me/theorems/5dd84398-f286-5e16-8d39-dad2466f3998
-- title:
--   Frame Transport: fin E val of is Rat
-- statement:
--   The Frame Transport construction uses the fin E val of is Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameConjStandardRationalMemUnitaryRational.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameConjStandardRationalMemUnitaryRational.lean#L30-L42

import Mathlib
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDetSmulSubOne
import Definitions.hex_3d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjStandardRationalMemUnitaryRational
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory.FrameTransport
noncomputable section
open GlobalTheory GlobalTheory.FrameTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FrameTransport.finE_val_of_isRat {D : D7} {V : HSp D} {g : GA D V} {a : Matrix (Fin V.rank) (Fin V.rank) D.host.E}
    (h : GlobalTheory.RatAut.IsRat V g a) :
    (Lev.finE V g).val = a.map (inclEAf D) := by sorry
