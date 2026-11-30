-- Prove2me | Theorems.hex_85.hex_a5.Thm_BaseChangeColon_intNumL_add
-- name    : BaseChangeColon.intNumL_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:42:24.052789+00:00
-- url     : https://prove2.me/theorems/85a5736b-7977-4d4c-8096-466cba744c1a
-- title:
--   Base Change Colon: int Num L add
-- statement:
--   The Base Change Colon construction uses the int Num L add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLCons.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLCons.lean#L14-L22

import Mathlib
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_f2.hex_80.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR

theorem BaseChangeColon.intNumL_add (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (V : Ideal (MRing ι F)) (d : ℕ) (hV : IsMultiProjPrime V)
    (hd : ringKrullDim (MRing ι F ⧸ V) = ((d + Fintype.card K : ℕ) : WithBot ℕ∞))
    (b b' : K → ℤ) (l : List (K → ℤ)) (hl : l.length + 1 = d) :
    intNumL F V ((b + b') :: l) = intNumL F V (b :: l) + intNumL F V (b' :: l) := by sorry
