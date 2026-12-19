-- Prove2me | Theorems.hex_70.hex_26.Thm_UpperTheory_V_Ws_h5
-- name    : UpperTheory.V.Ws.h5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:33:21.686945+00:00
-- url     : https://prove2.me/theorems/70264280-56f4-580e-8000-16b05474fe9c
-- title:
--   Ws: h5
-- statement:
--   The Ws construction uses the h5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/H5.lean#L14-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/H5.lean#L14-L53

import Definitions.hex_1a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_39.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_TwMapEx
import Definitions.hex_2e.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_TwMapUniq
import Definitions.hex_8f.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_TwChOps
import Definitions.hex_65.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_ClosedJ
import Definitions.hex_f3.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_LcOfKer
import Definitions.hex_9c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_Descend
import Definitions.hex_65.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_PhiTw
import Definitions.hex_38.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_H5
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp
open UpperTheory.V.Ws.H5

theorem UpperTheory.V.Ws.h5 :
    UIn → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), T.Fit → T.Deep → ∀ (c' : Coef l) (h : c.O ≤ c'.O) (K : Link T c' h) (X : Space (T.fr ∅) (inc h)) (B : W.UniversalOrdinaryDeterminantRing K.r) (Λ : W.LamObj K.r) (ι : PadicAlgCl l ≃+* ℂ) (J₀ : Ideal B.B), B.Modular ι J₀ Λ → ∀ φ : B.B →ₐ[c'.O] X.B, K.IsPhi X 0 B φ → ∀ J : Ideal X.B, J = J₀.map φ → ∀ (n : ℕ) (φ' : B.B →ₐ[c'.O] X.B), K.IsPhi X n B φ' → J₀.map φ' = J := by sorry
