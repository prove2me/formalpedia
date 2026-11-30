-- Prove2me | Theorems.hex_a1.hex_8d.Thm_GlobalTheory_CompanionTheory_WordProd_RowCell_jac_dropPlacing_equiv
-- name    : GlobalTheory.CompanionTheory.WordProd.RowCell.jac_dropPlacing_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:07:33.722134+00:00
-- url     : https://prove2.me/theorems/a18d6936-e53c-541c-83a8-60e925d94650
-- title:
--   Row Cell: jac drop Placing equiv
-- statement:
--   The Row Cell construction uses the jac drop Placing equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityOrderEmbedding.lean#L80-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityOrderEmbedding.lean#L80-L107

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_32.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactors
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_3a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOrderEmbedding
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory.CompanionTheory.FineProd (dropHom)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.RowCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r r' N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.WordProd.RowCell.jac_dropPlacing_equiv (d : Fin r → ℕ) (o : Fin r' → Fin r) (ho : StrictMono o)
    (hz : ∀ j, d j ≠ 0 → j ∈ Set.range o) (f : (Σ j, Fin (d j)) ≃ Fin N)
    (π : Representation ℂ (GL (Fin N) k) V) :
    Nonempty ((jac f π).Equiv
      ((jac (dropPlacing d o ho hz f) π).comp (dropHom d o) :
        Representation ℂ (Levi k fun j => Fin (d j)) _)) := by sorry
