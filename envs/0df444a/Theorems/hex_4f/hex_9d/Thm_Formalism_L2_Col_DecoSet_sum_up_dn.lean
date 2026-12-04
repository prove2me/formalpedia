-- Prove2me | Theorems.hex_4f.hex_9d.Thm_Formalism_L2_Col_DecoSet_sum_up_dn
-- name    : Formalism.L2.Col.DecoSet.sum_up_dn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:30.406976+00:00
-- url     : https://prove2.me/theorems/4f9d2c27-d0de-5b8d-8feb-c67259812de1
-- title:
--   Deco Set: sum up dn
-- statement:
--   The Deco Set construction uses the sum up dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedV.lean#L193-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedV.lean#L193-L255

import Mathlib
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV
import Theorems.hex_5a.hex_72.Thm_Formalism_L2_Col_DecoSet_upSet_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.DecoSet.sum_up_dn {M : Type*} [AddCommMonoid M] {P P' : ST} (hP : MoveHyp ST SG P)
    (hP' : MoveHyp ST SG P') (hne : P ≠ P') {q q' : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
    (hq' : q' ∈ P'.1.asIdeal) (hq2' : q' ∉ P'.1.asIdeal ^ 2) (d : DecoSet E n ST SG)
    (F : DecoSet E n ST SG → M) :
    ∑ d₁ ∈ (DecoSet.upSet_finite d P q).toFinset, ∑ d₂ ∈ (DecoSet.dnSetA_finite d₁ P' q' 1).toFinset, F d₂ =
      ∑ d₀ ∈ (DecoSet.dnSetA_finite d P' q' 1).toFinset, ∑ d₂ ∈ (DecoSet.upSet_finite d₀ P q).toFinset, F d₂ := by sorry
