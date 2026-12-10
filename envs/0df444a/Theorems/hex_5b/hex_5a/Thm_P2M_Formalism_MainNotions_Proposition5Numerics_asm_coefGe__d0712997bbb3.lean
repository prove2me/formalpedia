-- Prove2me | Theorems.hex_5b.hex_5a.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_asm_coefGe__d0712997bbb3
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_asm_coefGe__d0712997bbb3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:07:09.360646+00:00
-- url     : https://prove2.me/theorems/5b5adfdd-e4c1-5238-b262-d47e3ac38918
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics asm coef Ge  d0712997bbb3: P2 M Formalism Main Notions Proposition5 Numerics asm coef Ge  d0712997bbb3
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics asm coef Ge  d0712997bbb3 construction uses the P2 M Formalism Main Notions Proposition5 Numerics asm coef Ge  d0712997bbb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickVal.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickVal.lean#L73-L83

import Definitions.hex_26.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickLem
import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Theorems.hex_76.hex_3a.Thm_Formalism_MainNotions_Pf14_asm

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem P2M_Formalism_MainNotions_Proposition5Numerics_asm_coefGe__d0712997bbb3 {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
    (rho : TL J nL r × Fin (r + K) → ℕ) {A : MvPolynomial (TL J nL r × Fin r) (KK O)}
    {N : MvPolynomial (TL J nL r × Fin K) (KK O)} {t : ℝ} (hA : CoefGe p A 0) (hN : CoefGe p N t) :
    CoefGe p (asm Fr p O hk nL rho A N) t := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«asm_coefGe'» := P2M_Formalism_MainNotions_Proposition5Numerics_asm_coefGe__d0712997bbb3
