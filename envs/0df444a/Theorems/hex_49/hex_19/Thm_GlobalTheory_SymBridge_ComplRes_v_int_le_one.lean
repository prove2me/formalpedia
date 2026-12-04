-- Prove2me | Theorems.hex_49.hex_19.Thm_GlobalTheory_SymBridge_ComplRes_v_int_le_one
-- name    : GlobalTheory.SymBridge.ComplRes.v_int_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:55:07.994468+00:00
-- url     : https://prove2.me/theorems/491964da-37d6-5272-b2ea-201c30e8743e
-- title:
--   Compl Res: v int le one
-- statement:
--   The Compl Res construction uses the v int le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ResiduesOfCompletionAtPrimeWithUniformizer.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ResiduesOfCompletionAtPrimeWithUniformizer.lean#L35-L35

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}

theorem GlobalTheory.SymBridge.ComplRes.v_int_le_one (h : IsCompl P q ι ϖ) (r : 𝓞 E) : valuation k (ι (r : E)) ≤ 1 := by sorry
