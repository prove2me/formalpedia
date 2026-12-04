-- Prove2me | Theorems.hex_59.hex_6a.Thm_PositivityTheory_Exh_equiv_triple_product_of_iso
-- name    : PositivityTheory.Exh.equiv_triple_product_of_iso
-- status  : Open
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:45.356603+00:00
-- url     : https://prove2.me/theorems/596a5c37-b99d-55f6-8c1d-d58aa45b3945
-- title:
--   Exh: equiv triple product of iso
-- statement:
--   The Exh construction uses the equiv triple product of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/EquivTripleProductOfIso.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/EquivTripleProductOfIso.lean#L46-L49

import Mathlib
import Definitions.hex_ff.hex_32.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidDefs
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_36.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EquivTripleProductOfIso
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdFlatten
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
unseal GlobalTheory.ProdFlatten.one GlobalTheory.ProdFlatten.two GlobalTheory.ProdFlatten.mp GlobalTheory.ProdFlatten.pr GlobalTheory.ProdFlatten.Iso

theorem PositivityTheory.Exh.equiv_triple_product_of_iso {c a m b N nA nM nB m' : ℕ} (z : Fin c → IrrGL k) (A : Fin a → IrrGL k) (M : Fin m → IrrGL k) (B : Fin b → IrrGL k)
    (hd : ∑ a, (z a).1 = N) (hA : ∑ a, (A a).1 = nA) (hM : ∑ a, (M a).1 = nM) (hB : ∑ a, (B a).1 = nB)
    (h2 : nM + nB = m') (h1 : nA + m' = N) (H : Iso (pr z hd) (two h1 (pr A hA) (two h2 (pr M hM) (pr B hB)))) :
    Nonempty ((prodIrr z hd).Equiv (T3 h2 h1 (prodIrr A hA) (prodIrr B hB) (prodIrr M hM))) := by sorry
