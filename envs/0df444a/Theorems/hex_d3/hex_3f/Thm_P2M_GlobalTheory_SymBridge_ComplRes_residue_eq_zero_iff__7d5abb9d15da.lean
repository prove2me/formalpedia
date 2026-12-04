-- Prove2me | Theorems.hex_d3.hex_3f.Thm_P2M_GlobalTheory_SymBridge_ComplRes_residue_eq_zero_iff__7d5abb9d15da
-- name    : P2M_GlobalTheory_SymBridge_ComplRes_residue_eq_zero_iff__7d5abb9d15da
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:42.284425+00:00
-- url     : https://prove2.me/theorems/d33fbc3c-52ec-5f84-9f47-c3d7c7fc0d36
-- title:
--   P2 M Global Theory Sym Bridge Compl Res residue eq zero iff  7d5abb9d15da: P2 M Global Theory Sym Bridge Compl Res residue eq zero iff  7d5abb9d15da
-- statement:
--   The P2 M Global Theory Sym Bridge Compl Res residue eq zero iff  7d5abb9d15da construction uses the P2 M Global Theory Sym Bridge Compl Res residue eq zero iff  7d5abb9d15da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ResiduesOfCompletionAtPrimeWithUniformizer.lean#L333-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ResiduesOfCompletionAtPrimeWithUniformizer.lean#L333-L338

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

theorem P2M_GlobalTheory_SymBridge_ComplRes_residue_eq_zero_iff__7d5abb9d15da (y : 𝒪[k]) : IsLocalRing.residue 𝒪[k] y = 0 ↔ valuation k (y : k) < 1 := by sorry

alias «GlobalTheory».«SymBridge».«ComplRes».«residue_eq_zero_iff'» := P2M_GlobalTheory_SymBridge_ComplRes_residue_eq_zero_iff__7d5abb9d15da
