-- Prove2me | Theorems.hex_d6.hex_d8.Thm_GlobalTheory_SuppFirstBlock_mem_KO_of_inSupp
-- name    : GlobalTheory.SuppFirstBlock.mem_KO_of_inSupp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:35.553598+00:00
-- url     : https://prove2.me/theorems/d6d8bbb9-eb8e-4863-b255-628602ed4989
-- title:
--   Supp First Block: mem KO of in Supp
-- statement:
--   The Supp First Block construction uses the mem KO of in Supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIntegralGLOfInParahoricDatumSupportMulBlockDi.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIntegralGLOfInParahoricDatumSupportMulBlockDi.lean#L29-L43

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_75.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntegralGLOfInParahoricDatumSupportMulBlockDi
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory.SuppFirstBlock

theorem GlobalTheory.SuppFirstBlock.mem_KO_of_inSupp : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (A D E : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (z : Matrix (A ⊕ E) (A ⊕ D) k) (x : GL A k) (y : GL D k),
    InSupp z → InSupp (z * (emb₂ k (Equiv.refl (A ⊕ D)) (x, y) : Matrix (A ⊕ D) (A ⊕ D) k)) → x ∈ KO k A := by sorry
