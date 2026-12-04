-- Prove2me | Theorems.hex_d6.hex_d8.Thm_Formalism_L2_DIV_FoOf_num
-- name    : Formalism.L2.DIV.FoOf_num
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:54.332045+00:00
-- url     : https://prove2.me/theorems/d6d844fe-2e3b-582c-b8f7-2b88215f321f
-- title:
--   DIV: Fo Of num
-- statement:
--   The DIV construction uses the Fo Of num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L706-L713
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L706-L713

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
open NumberField IsDedekindDomain Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}

theorem Formalism.L2.DIV.FoOf_num {Bs : DefBase K} {Df0 : DefSide Bs} {Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {Nn : IndefNum Bs}
    (P : IndefCore Df0 Df1 Dc Sp Nn) (Nd : NumDatum) (eJ : Bs.J ≃ Fin Nd.R.m)
    (hF : ∀ y j, Nn.F0 y j = Nd.Fj ((eJ j).1 + 1) y) :
    FoOf P = ∑ j, ∑ y ∈ P.base.Tw, lw y * ((ramw y : ℝ) * Nd.Fj ((eJ j).1 + 1) y) := by sorry
