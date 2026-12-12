-- Prove2me | Theorems.hex_92.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_multidegree_sum_eq_target_degrees
-- name    : Formalism.MainNotions.ColumnSystems.Pf.multidegree_sum_eq_target_degrees
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:51:39.744219+00:00
-- url     : https://prove2.me/theorems/9294d3b5-61a5-5aa9-91ad-9ea03cf73952
-- title:
--   Pf: multidegree sum eq target degrees
-- statement:
--   The Pf construction uses the multidegree sum eq target degrees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RigFactorWeightedHomogeneousLetter.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RigFactorWeightedHomogeneousLetter.lean#L55-L66

import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
variable (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (h2 : 2 ≤ numSeg X.TT)
  (hβ : ∀ j, BLk C0 Cde CE1 CE2 X E j (β j))
  (Cs : ∀ j, ColSys C0 CE1 CE2 X O S.w mu β L j (G j)) (hG0 : ∀ j, G j ≠ 0) (j0 : Fin (numSeg X.TT)) (Std : MonH X)
  (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j)
  (stdEq : Std = rig L (fun j => (Cs j).a0) j0 +
      ((∑ j, ∑ a, (Cs j).pl a) + ∑ a, multMk X β a • aMk C0 CE1 CE2 X a))
include hS hD h2 hβ hG0 hStd stdEq

theorem Formalism.MainNotions.ColumnSystems.Pf.multidegree_sum_eq_target_degrees (l : X.TT × Bool) : ((∑ j, L.jp j * dgH (topEnd X j) l) + multideg (rig L (fun j => (Cs j).a0) j0) l) +
      ((∑ j, ∑ a, (Cs j).dgC a l) + ((∑ j, ∑ i, L.lv j i * (l2P C0 CE1 CE2 mu X β j i * dgH (l2x C0 CE1 CE2 mu X β j i) l)) +
      ∑ a, multMk X β a * dgMk C0 CE1 CE2 X a l)) = hhDegs X.TT X.aT X.bT l := by sorry
