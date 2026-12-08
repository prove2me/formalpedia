-- Prove2me | Theorems.hex_8d.hex_61.Thm_Formalism_MainNotions_TestSideCounting_subst_eq_Lin
-- name    : Formalism.MainNotions.TestSideCounting.subst_eq_Lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:07:00.627568+00:00
-- url     : https://prove2.me/theorems/8d619051-1043-5581-8be3-9c410b6ef007
-- title:
--   Test Side Counting: subst eq Lin
-- statement:
--   The Test Side Counting construction uses the subst eq Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormalDegreeZeroMul.lean#L150-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormalDegreeZeroMul.lean#L150-L168

import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
variable (p n' : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O] (w : O) (r : ℕ) {k : ℕ}
  (g : Matrix (Fin k) (Fin k) (WF p n'))

theorem Formalism.MainNotions.TestSideCounting.subst_eq_Lin (f : MvPolynomial (TV n' k) (KK O)) :
    subst p n' O w n' r g f = Lin (Nsub p n' O w r g) f := by sorry
