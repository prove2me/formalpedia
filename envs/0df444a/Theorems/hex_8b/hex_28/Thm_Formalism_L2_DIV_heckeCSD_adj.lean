-- Prove2me | Theorems.hex_8b.hex_28.Thm_Formalism_L2_DIV_heckeCSD_adj
-- name    : Formalism.L2.DIV.heckeCSD_adj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:25:00.388306+00:00
-- url     : https://prove2.me/theorems/8b28eddd-fe16-5e85-a843-4d757a9ce9b6
-- title:
--   DIV: hecke CSD adj
-- statement:
--   The DIV construction uses the hecke CSD adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundColumns.lean#L103-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundColumns.lean#L103-L115

import Mathlib
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
  {ST SG' : Finset (HeightOneSpectrum (𝓞 E))}
  (S : Col.GSD K) (h : S.Ok) (c : Col.DecoPts S E n ST SG') (SG : Finset (HeightOneSpectrum (𝓞 E)))
  (S0 : Set (HeightOneSpectrum (𝓞 E)))

theorem Formalism.L2.DIV.heckeCSD_adj (x : offSub ST SG SG' S0 × ℕ) :
    ∃ y, ∀ f g : (S.toCSD h).Forms,
      (S.toCSD h).csum (heckeCSD S h c SG S0 x f : (S.toCSD h).Cl → (S.toCSD h).V) (g : (S.toCSD h).Cl → (S.toCSD h).V) =
        (S.toCSD h).csum (f : (S.toCSD h).Cl → (S.toCSD h).V)
          (heckeCSD S h c SG S0 y g : (S.toCSD h).Cl → (S.toCSD h).V) := by sorry
