-- Prove2me | Theorems.hex_61.hex_cb.Thm_GroundTheory_Global_Elliptic_exists_cmCurve_toEll_of_j_eq
-- name    : GroundTheory.Global.Elliptic.exists_cmCurve_toEll_of_j_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:15:52.675395+00:00
-- url     : https://prove2.me/theorems/61cbc71b-114c-52a4-b3de-6042d38274e8
-- title:
--   Elliptic: exists cm Curve to Ell of j eq
-- statement:
--   The Elliptic construction uses the exists cm Curve to Ell of j eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassFieldModels.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassFieldModels.lean#L37-L44

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
omit [Algebra K ℂ]

theorem GroundTheory.Global.Elliptic.exists_cmCurve_toEll_of_j_eq (x : ELL K) (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (hW : W.j = ELL.j x) :
    ∃ h : Nonempty (isogEnd W ≃+* 𝓞 K), (⟨W, h⟩ : CMCurve K).toEll = x := by sorry
