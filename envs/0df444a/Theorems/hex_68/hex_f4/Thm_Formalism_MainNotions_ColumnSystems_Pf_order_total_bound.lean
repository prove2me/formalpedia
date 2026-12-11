-- Prove2me | Theorems.hex_68.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_order_total_bound
-- name    : Formalism.MainNotions.ColumnSystems.Pf.order_total_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:46:41.649877+00:00
-- url     : https://prove2.me/theorems/68f4d2ee-660f-572a-941a-6eba1486eda7
-- title:
--   Pf: order total bound
-- statement:
--   The Pf construction uses the order total bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean#L57-L72

import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
import Definitions.hex_da.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreDef
import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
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
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O] {w : O}
  {g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')}
  {J : Type} [Fintype J] {A : J → Type} [∀ j, Fintype (A j)] {B : J → Type} [∀ j, Fintype (B j)] {M : Type} [Fintype M]

theorem Formalism.MainNotions.ColumnSystems.Pf.order_total_bound {sR : RHH O X} {dR : ℕ} (hR : InWjRg X.p X.n' O w 1 (hhLetters X.TT) g sR dR)
    {sC : ∀ j, A j → RHH O X} {dC : ∀ j, A j → ℕ} (hC : ∀ j a, InWjRg X.p X.n' O w 1 (hhLetters X.TT) g (sC j a) (dC j a))
    {sH : ∀ j, B j → RHH O X} {dH : ∀ j, B j → ℕ} (hH : ∀ j i, InWjRg X.p X.n' O w 1 (hhLetters X.TT) g (sH j i) (dH j i))
    {sM : M → RHH O X} {dM : M → ℕ} (hM : ∀ a, InWjRg X.p X.n' O w 1 (hhLetters X.TT) g (sM a) (dM a))
    (lv : ∀ j, B j → ℕ) (mult : M → ℕ) :
    InWjRg X.p X.n' O w 1 (hhLetters X.TT) g
      (sR * ((∏ j, ∏ a, sC j a) * ((∏ j, ∏ i, sH j i ^ lv j i) * ∏ a, sM a ^ mult a)))
      (dR + ((∑ j, ∑ a, dC j a) + ((∑ j, ∑ i, lv j i * dH j i) + ∑ a, mult a * dM a))) := by sorry
