-- Prove2me | Theorems.hex_d4.hex_2d.Thm_Formalism_MainNotions_LemmaBAlt_inter_iso
-- name    : Formalism.MainNotions.LemmaBAlt.inter_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:48:23.110419+00:00
-- url     : https://prove2.me/theorems/d42d2c4c-ebcb-55eb-b909-62538dcfe489
-- title:
--   Lemma BAlt: inter iso
-- statement:
--   The Lemma BAlt construction uses the inter iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean#L68-L88

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Formalism.MainNotions.LemmaBAlt.inter_iso (E : GLOps n K V) (E' : GLOps n K W) (T : V →ₗ[K] W) (hT : ∀ a b x, T (E a b x) = E' a b (T x))
    (lam : Fin n → ℤ) (x : V) (hx : x ∈ isoSub E lam) : T x ∈ isoSub E' lam := by sorry
