-- Prove2me | Theorems.hex_68.hex_b4.Thm_Formalism_L2_PairingIndexBounds_Ent_rename_prod_expand
-- name    : Formalism.L2.PairingIndexBounds.Ent.rename_prod_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:35:59.600766+00:00
-- url     : https://prove2.me/theorems/68b45a20-b1df-58b8-8213-364415f94be7
-- title:
--   Ent: rename prod expand
-- statement:
--   The Ent construction uses the rename prod expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/CoefficientProductHolds.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/CoefficientProductHolds.lean#L62-L74

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.L2.G.Model.TS
variable {R B σ τ : Type*} [CommRing R] [Fintype B]

theorem Formalism.L2.PairingIndexBounds.Ent.rename_prod_expand [DecidableEq B] (em : B → σ → τ) (F : B → MvPolynomial σ R) :
    ∏ b, rename (em b) (F b) = ∑ p ∈ Fintype.piFinset (fun b => (F b).support),
      monomial (dGlue em p) (∏ b, coeff (p b) (F b)) := by sorry
