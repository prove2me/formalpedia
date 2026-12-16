-- Prove2me | Theorems.hex_d2.hex_35.Thm_GlobalTheory_FlatTw_TwSec_sig_mem_suppOn
-- name    : GlobalTheory.FlatTw.TwSec.sig_mem_suppOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:12:47.346339+00:00
-- url     : https://prove2.me/theorems/d2357297-4a29-51cc-b348-3c861a415aa3
-- title:
--   Tw Sec: sig mem supp On
-- statement:
--   The Tw Sec construction uses the sig mem supp On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MulSmulIdemMem.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MulSmulIdemMem.lean#L80-L81

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_7a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSecInhabited
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Theorems.hex_b1.hex_97.Thm_GlobalTheory_FlatLine_ConstSec_sig_mem_suppOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.FlatTw
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine
  GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
variable {U x}
open GlobalTheory.FlatTw.TwSec
variable {Z : Comp Xo c} {G₀ G₁ : WTZ E}

theorem GlobalTheory.FlatTw.TwSec.sig_mem_suppOn (s : TwSec U x Z G₀) : s.sig ∈ suppOn Z := by sorry
