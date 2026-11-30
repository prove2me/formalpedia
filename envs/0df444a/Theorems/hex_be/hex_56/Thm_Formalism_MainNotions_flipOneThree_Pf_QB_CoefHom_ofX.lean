-- Prove2me | Theorems.hex_be.hex_56.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_ofX
-- name    : Formalism.MainNotions.flipOneThree.Pf.QB.CoefHom.ofX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:57:40.270209+00:00
-- url     : https://prove2.me/theorems/be56ae7d-78bb-523d-8d2a-2b2f5a7ed618
-- title:
--   Coef Hom: of X
-- statement:
--   The Coef Hom construction uses the of X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L130-L136

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A : Type} [CommRing A] {r : ℕ} {σ : Type}

theorem Formalism.MainNotions.flipOneThree.Pf.QB.CoefHom.ofX (w : σ) : CoefHom (A := A) (r := r) 0 (X w) := by sorry
