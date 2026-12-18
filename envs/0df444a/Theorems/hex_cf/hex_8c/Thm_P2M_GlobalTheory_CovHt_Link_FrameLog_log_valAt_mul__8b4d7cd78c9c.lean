-- Prove2me | Theorems.hex_cf.hex_8c.Thm_P2M_GlobalTheory_CovHt_Link_FrameLog_log_valAt_mul__8b4d7cd78c9c
-- name    : P2M_GlobalTheory_CovHt_Link_FrameLog_log_valAt_mul__8b4d7cd78c9c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:47:56.340795+00:00
-- url     : https://prove2.me/theorems/cf8ced05-242d-54f3-b835-97989574a261
-- title:
--   P2 M Global Theory Cov Ht Link Frame Log log val At mul  8b4d7cd78c9c: P2 M Global Theory Cov Ht Link Frame Log log val At mul  8b4d7cd78c9c
-- statement:
--   The P2 M Global Theory Cov Ht Link Frame Log log val At mul  8b4d7cd78c9c construction uses the P2 M Global Theory Cov Ht Link Frame Log log val At mul  8b4d7cd78c9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L43-L46

import Mathlib
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Definitions.hex_cf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {v : HeightOneSpectrum (𝓞 F)} (ε : Ext v) (y : AlgPt Y)

theorem P2M_GlobalTheory_CovHt_Link_FrameLog_log_valAt_mul__8b4d7cd78c9c {a b : Y.Fn} (ha : UnitAt (below y.1) a) (hb : UnitAt (below y.1) b) :
    Real.log (ε.w (valAt y.1 (a * b))) = Real.log (ε.w (valAt y.1 a)) + Real.log (ε.w (valAt y.1 b)) := by sorry

alias «GlobalTheory».«CovHt».«Link».«FrameLog».«log_valAt_mul'» := P2M_GlobalTheory_CovHt_Link_FrameLog_log_valAt_mul__8b4d7cd78c9c
