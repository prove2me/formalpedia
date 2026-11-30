-- Prove2me | Theorems.hex_b9.hex_01.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_degAt_ext
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.mem_degAt_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:35:54.643567+00:00
-- url     : https://prove2.me/theorems/b901fa17-8240-5a56-9e69-ec9d534ea11a
-- title:
--   Pf: mem deg At ext
-- statement:
--   The Pf construction uses the mem deg At ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/M0LeBwOfIsW.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/M0LeBwOfIsW.lean#L50-L60

import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
import Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.mem_degAt_ext {R : Type} [CommRing R] (j : ℤ) {n : ℕ} {bb : Fin (segN X.F j) → ℕ}
    {A : MvPolynomial (Fin (segN X.F j) × Fin n) R} (hA : A ∈ Pol R n bb) (x : ℤ) :
    DegAt x (Function.extend (segE X.F j) bb 0 x) (segRen X.F j R n A) := by sorry
