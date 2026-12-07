-- Prove2me | Theorems.hex_55.hex_43.Thm_UpperTheory_V_Ws_x1
-- name    : UpperTheory.V.Ws.x1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:57.618044+00:00
-- url     : https://prove2.me/theorems/5543e8ba-c97e-5908-82c4-05518e0f28f2
-- title:
--   Ws: x1
-- statement:
--   The Ws construction uses the x1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/IncLoc.lean#L97-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/IncLoc.lean#L97-L117

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_84.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ContResQ
import Definitions.hex_44.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ThFacts
import Definitions.hex_29.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_NotDvdIndex
import Definitions.hex_2f.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_DefEx
import Definitions.hex_ac.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_Descend
import Definitions.hex_5f.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_AdFacts
import Definitions.hex_81.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_SpDims
import Definitions.hex_54.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ExAbove
import Definitions.hex_8f.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_DualZero
import Definitions.hex_92.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_RankAdjLe
import Definitions.hex_0e.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_AbsPres
import Definitions.hex_e7.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_MuLoc
import Definitions.hex_c5.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_MuQuot
import Definitions.hex_ba.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_PresQuot
import Definitions.hex_4e.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_IncLoc
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.x1 :
    CohomologyHyp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), T.Fit → T.Deep → ∀ (c' : Coef l) (h : c.O ≤ c'.O) (s : PD T.ι (G T.F Ω) (ResidueField c'.O)), (T.fr ∅).IsRes ((residue c'.O).comp (inc h)) s →
      ∀ (R : Type) [CommRing R] [Algebra c'.O R] [IsCO c'.O R] (P : PD T.ι (G T.F Ω) R), (T.fr ∅).IsDef (inc h) s P →
      ∃ (a b : ℕ) (π : MvPowerSeries (Fin a) c'.O →ₐ[c'.O] R) (f : Fin b → MvPowerSeries (Fin a) c'.O), Function.Surjective π ∧
        RingHom.ker π = Ideal.span (Set.range f) ∧ b + 2 + 2 * T.d ≤ a + 2 * Nat.card T.ι := by sorry
