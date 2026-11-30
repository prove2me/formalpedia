-- Prove2me | Theorems.hex_d4.hex_13.Thm_UpperTheory_Esk_LinearTraceIdentity_op_kern
-- name    : UpperTheory.Esk.LinearTraceIdentity.op_kern
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:51.978903+00:00
-- url     : https://prove2.me/theorems/d4136a19-60f0-55a1-8090-75a0152b0613
-- title:
--   Linear Trace Identity: op kern
-- statement:
--   The Linear Trace Identity construction uses the op kern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/E6OfLinearTraceIdentity.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/E6OfLinearTraceIdentity.lean#L12-L22

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_df.hex_71.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_E6OfLinearTraceIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.LinearTraceIdentity
open UpperTheory.Esk

theorem UpperTheory.Esk.LinearTraceIdentity.op_kern {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf) (k : I → ℕ) (a : ι → Gf)
    (y : D.Y) (hs : ∀ i, Summable fun γ : PG F =>
      D.ee ((D.rep y.1)⁻¹ * (D.j γ.out)⁻¹ * (D.rep y.1 * a i)) * (qq k y.2 (D.act γ.out y.2) * D.J k γ.out y.2)) :
    Dat.Op a (D.Kern k y) (y.2, D.rep y.1) = ∑' γ : PG F, D.kk k a γ y := by sorry
