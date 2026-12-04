-- Prove2me | Theorems.hex_85.hex_b0.Thm_GlobalTheory_SymBridge_EntryBases_eN_val
-- name    : GlobalTheory.SymBridge.EntryBases.eN_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:55:11.274337+00:00
-- url     : https://prove2.me/theorems/85b0b6f8-a67d-5740-9006-2e403ed5304c
-- title:
--   Entry Bases: e N val
-- statement:
--   The Entry Bases construction uses the e N val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CompletionChainLatticeEntriesAgree.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CompletionChainLatticeEntriesAgree.lean#L91-L92

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgree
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
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.EntryBases
variable {E k : Type} [Field E] [Field k]

theorem GlobalTheory.SymBridge.EntryBases.eN_val {N : ℕ} (i : Fin N) : Loc.eN E N i.val = Pi.single i 1 := by sorry
