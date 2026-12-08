-- Prove2me | Theorems.hex_a5.hex_d1.Thm_GlobalTheory_Mem_Col2_TopCh_int_of_sub
-- name    : GlobalTheory.Mem.Col2.TopCh.int_of_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:04:59.21686+00:00
-- url     : https://prove2.me/theorems/a5d1e2eb-8e73-535f-b793-eed1d7c4570b
-- title:
--   Top Ch: int of sub
-- statement:
--   The Top Ch construction uses the int of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QbKLeLocLev.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QbKLeLocLev.lean#L55-L58

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_dd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QbKLeLocLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
open scoped TensorProduct Topology
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
attribute [local instance] rlt_top rlt_topRing
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TopCh
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}

theorem GlobalTheory.Mem.Col2.TopCh.int_of_sub {P : HeightOneSpectrum (𝓞 E)} {A : Matrix (Fin n) (Fin n) (P.adicCompletion E)}
    (h : ∀ i j, A i j - (1 : Matrix (Fin n) (Fin n) (P.adicCompletion E)) i j ∈ P.adicCompletionIntegers E) : qbInt A := by sorry
