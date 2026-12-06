-- Prove2me | Theorems.hex_53.hex_10.Thm_UpperTheory_V_Ws_Po_onCompClosed
-- name    : UpperTheory.V.Ws.Po.onCompClosed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:14:00.619962+00:00
-- url     : https://prove2.me/theorems/53100301-3f6c-510a-838d-b845d234ecdc
-- title:
--   Po: on Comp Closed
-- statement:
--   The Po construction uses the on Comp Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/OnCompClosed.lean#L38-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/OnCompClosed.lean#L38-L107

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_36.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_OnCompClosed
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Po.onCompClosed :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] (Γ ι : Type) [Group Γ] [TopologicalSpace Γ] [Fintype ι] [DecidableEq ι]
      (rbar : Γ →* Matrix ι ι (ResidueField O)) (P : Cond O rbar) (ρ₀ : Γ →* Matrix ι ι O), P.IsClosed →
      ∀ (U : Type) [CommRing U] [Algebra O U] [IsCO O U] (ρ : Lift O rbar U), Represents P ρ → ∀ J : Ideal U,
      (∀ (C : Type) [CommRing C] [Algebra O C] [IsCO O C] (f : U →ₐ[O] C), OnComp P ρ₀ (ρ.map f) ↔ J ≤ RingHom.ker f) →
      Cond.IsClosed (rbar := rbar) fun _ _ _ _ r => OnComp P ρ₀ r := by sorry
