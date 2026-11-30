-- Prove2me | Theorems.hex_a1.hex_29.Thm_Formalism_MainNotions_G_ColumnFamilies_linearIndependent_standardWords_by_weight
-- name    : Formalism.MainNotions.G.ColumnFamilies.linearIndependent_standardWords_by_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:35.798925+00:00
-- url     : https://prove2.me/theorems/a1299c22-a18f-553e-bd73-7e33fd4eee36
-- title:
--   Column Families: linear Independent standard Words by weight
-- statement:
--   The Column Families construction uses the linear Independent standard Words by weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L132-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L132-L185

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable (D : Formalism.BasicNotions.D7) (F : Type) [Field F] [CharZero F] {N m : ℕ} (LL : Letters (Fin N)) (i : Fin (N + 1))
  (pi : Set (Fin m → ℤ))
include D

theorem Formalism.MainNotions.G.ColumnFamilies.linearIndependent_standardWords_by_weight (hE4 : TypeSumsByEvaluation) {k : ℕ} (e : Fin m → Fin k) (dcd : Fin k → Option (Fin m))
    (hd1 : ∀ a, dcd (e a) = some a) (hd2 : ∀ c a, dcd c = some a → c = e a) (hpi : DomLowerSet pi)
    {X : Type} (v : X → MvPolynomial (Fin N × Fin k) F) (lab : X → Fin (N + 1) → Fin m → ℤ)
    (J : X → ℤ → Finset (Fin m)) (hpath : ∀ x, ∃ b, ∃ P : PPath m N LL b, P.mu = lab x)
    (hst : ∀ x, IsSt (lab x) (J x))
    (hev : ∀ x y, ∃ t : F, Tev dcd y (v x) = t • Psi F (lab x) (J x)) :
    Submodule.span F (Set.range v) ⊓ (⨆ a ∈ pi, isoSub (glOpsE F LL {j | j.val < i.val} e) a) =
      Submodule.span F (v '' {x | lab x i ∈ pi}) := by sorry
