-- Prove2me | Theorems.hex_5a.hex_e7.Thm_Formalism_MainNotions_DIV_HookProducts_sharp_functional_bound_family
-- name    : Formalism.MainNotions.DIV.HookProducts.sharp_functional_bound_family
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:14:23.128922+00:00
-- url     : https://prove2.me/theorems/5ae70cdf-4eee-57e5-a35f-8ff510ee4c64
-- title:
--   Hook Products: sharp functional bound family
-- statement:
--   The Hook Products construction uses the sharp functional bound family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/SharpFunctionalBoundFamily.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/SharpFunctionalBoundFamily.lean#L107-L114

import Mathlib
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_55.hex_3a.Def_Formalism_SharpRestriction_Divisibility_HookProducts_NormAtEqSqrtMajAt
import Definitions.hex_76.hex_38.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LambdaZeroLeFourB
import Definitions.hex_3a.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_SharpFunctionalBoundFamily
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.MainNotions

theorem Formalism.MainNotions.DIV.HookProducts.sharp_functional_bound_family {eps : ℝ} (Fm : FamP eps) (CHf : List ℝ → ℝ)
    (Pt : Σ' x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, FunDat (Fm.D x i) (Fm.ex x hx i).p0)
    (hT : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (h : Pt.1 ≤ x) (i : Fm.Ix x), FunTies Fm CHf x hx i (Pt.2 x hx h i))
    (YF : Formalism.MainNotions.PrimeDegreeVariant.ProvF Fm) (hA : Formalism.MainNotions.PrimeDegreeVariant.AdmFB Fm YF) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (_ : Fm.x1 < x) (i : Fm.Ix x),
      (Fm.D x i).div.RR.muMax + meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e)) ≤
        (Fm.L x i).sc.x ^ sharpFunctionalExponent CHf Fm.cOut * (Fm.L x i).sc.b := by sorry
