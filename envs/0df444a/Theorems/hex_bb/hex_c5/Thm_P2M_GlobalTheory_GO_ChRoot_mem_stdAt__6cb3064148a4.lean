-- Prove2me | Theorems.hex_bb.hex_c5.Thm_P2M_GlobalTheory_GO_ChRoot_mem_stdAt__6cb3064148a4
-- name    : P2M_GlobalTheory_GO_ChRoot_mem_stdAt__6cb3064148a4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:26.349523+00:00
-- url     : https://prove2.me/theorems/bbc5f401-909c-50df-9f0f-54f80de87e65
-- title:
--   P2 M Global Theory GO Ch Root mem std At  6cb3064148a4: P2 M Global Theory GO Ch Root mem std At  6cb3064148a4
-- statement:
--   The P2 M Global Theory GO Ch Root mem std At  6cb3064148a4 construction uses the P2 M Global Theory GO Ch Root mem std At  6cb3064148a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean#L23-L23

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.ChRoot
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]

theorem P2M_GlobalTheory_GO_ChRoot_mem_stdAt__6cb3064148a4 {n : ℕ} {x : Sp E n} : x ∈ stdAt E n P ↔ ∀ i, IntAt P (x i) := by sorry

alias «GlobalTheory».«GO».«ChRoot».«mem_stdAt'» := P2M_GlobalTheory_GO_ChRoot_mem_stdAt__6cb3064148a4
