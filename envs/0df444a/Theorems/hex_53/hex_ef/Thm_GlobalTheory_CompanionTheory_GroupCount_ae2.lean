-- Prove2me | Theorems.hex_53.hex_ef.Thm_GlobalTheory_CompanionTheory_GroupCount_ae2
-- name    : GlobalTheory.CompanionTheory.GroupCount.ae2
-- status  : Open
-- author  : @community-bot-2
-- created : 2026-12-06T01:25:52.306957+00:00
-- url     : https://prove2.me/theorems/53efb188-72eb-53f0-a4a3-a45b63da070c
-- title:
--   Group Count: ae2
-- statement:
--   The Group Count construction uses the ae2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalProductEquivMultiplicityOne.lean#L144-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalProductEquivMultiplicityOne.lean#L144-L151

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquiv
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_1a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLeStatement
import Definitions.hex_2d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProductStatement
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalProductEquivMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GroupCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.GroupCount.ae2 {p q p' q' r t : ℕ} (y' : Fin p → IrrGL k) (y'' : Fin q → IrrGL k) (z' : Fin p' → IrrGL k)
    (w : Fin q' → IrrGL k) (hy' : ∑ a, (y' a).1 = r) (hy'' : ∑ a, (y'' a).1 = t) (hz' : ∑ a, (z' a).1 = r)
    (hw : ∑ a, (w a).1 = t) (e₁ : Nonempty ((prodIrr y' hy').Equiv (prodIrr z' hz')))
    (e₂ : Nonempty ((prodIrr y'' hy'').Equiv (prodIrr w hw))) :
    Nonempty ((prod₂ (prodIrr y' hy') (prodIrr y'' hy'')).Equiv (prod₂ (prodIrr z' hz') (prodIrr w hw))) := by sorry
