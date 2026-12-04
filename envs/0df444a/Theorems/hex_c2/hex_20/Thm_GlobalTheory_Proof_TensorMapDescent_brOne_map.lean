-- Prove2me | Theorems.hex_c2.hex_20.Thm_GlobalTheory_Proof_TensorMapDescent_brOne_map
-- name    : GlobalTheory.Proof.TensorMapDescent.brOne_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:12:40.246023+00:00
-- url     : https://prove2.me/theorems/c220f635-9e5e-5bad-a0e0-ff87f48cc960
-- title:
--   Tensor Map Descent: br One map
-- statement:
--   The Tensor Map Descent construction uses the br One map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TensorMapDescent.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TensorMapDescent.lean#L159-L162

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_58.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OnePlaceBranchStatement
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.TensorMapDescent
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {N : ℕ} (hN : N = n + 1)

theorem GlobalTheory.Proof.TensorMapDescent.brOne_map [CharZero K] [CharZero K'] (lam : DomWeight N) (sg : DomWeight n) (f : MvPolynomial (Fin N × Fin N) K) :
    GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.brOne K' hN lam sg (map φ f) = map φ (GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.brOne K hN lam sg f) := by sorry
