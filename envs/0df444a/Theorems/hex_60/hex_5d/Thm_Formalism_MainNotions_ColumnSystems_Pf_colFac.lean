-- Prove2me | Theorems.hex_60.hex_5d.Thm_Formalism_MainNotions_ColumnSystems_Pf_colFac
-- name    : Formalism.MainNotions.ColumnSystems.Pf.colFac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T04:51:26.469951+00:00
-- url     : https://prove2.me/theorems/605d0152-7572-54f6-a6c7-2c731002ceab
-- title:
--   Pf: col Fac
-- statement:
--   The Pf construction uses the col Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProd.lean#L97-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProd.lean#L97-L128

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_2c.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProd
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} (j : Fin (numSeg X.TT))
  (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ) (I'' : ℤ → Finset (Fin X.m))
variable {vecc : Fin (2 * segS X.TT j + 1) → Bool} {B : Fin (2 * segS X.TT j + 1) → ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.colFac (S : UniformizedDVR X.p O) (hS : S.SqP) (hn : 1 ≤ X.n') (h2 : 2 ≤ numSeg X.TT)
    (h : PH vecc B ka (nuS C0 CE1 CE2 mu X β j)) (hvec : ∀ a, (lamS X j a.succ).2 = vecc a) (c : ℤ) :
    IsFac S.w (fCS C0 CE1 CE2 mu X β j ka O I'' c) (oCS C0 CE1 CE2 mu X β j ka c)
      (monomial (plS C0 CE1 CE2 mu X β j c) 1 *
        ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (Kcol (KK O) ka c (2 * segS X.TT j + 1) (I'' c)))) := by sorry
