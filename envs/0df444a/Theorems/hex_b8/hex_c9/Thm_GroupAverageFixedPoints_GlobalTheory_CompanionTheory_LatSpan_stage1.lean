-- Prove2me | Theorems.hex_b8.hex_c9.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_stage1
-- name    : GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.stage1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:38:19.005412+00:00
-- url     : https://prove2.me/theorems/b8c9f976-4a00-53fb-a34e-a17e6d59f086
-- title:
--   Lat Span: stage1
-- statement:
--   The Lat Span construction uses the stage1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeFamilyAdoptionSecond.lean#L482-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeFamilyAdoptionSecond.lean#L482-L518

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module NumberField
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
open GlobalTheory.IndefiniteRowSideFullHecke.SemilinearExtensionBases GlobalTheory.IndefiniteRowSideFullHecke.FractionalBaseInclusion Formalism.BasicNotions Formalism.IndefR.NX
variable {D : D7} (c : NChoice D) (w : D.what₂.places.Pl)
attribute [local instance] algKK
variable {c w}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.stage1 (ht : NChTie D c) (j : ℕ) (S : RatDat D.ntw) (hks : (S.A j).IsKsForm)
    (rho : RhoStab S j) (chi : ChiInLL0 S j)
    (eF : D.nexp.Fm (c.twI w) j (c.sd w) ≃ₗ[FractionRing (D.ntw.O (c.twI w))] Fm S (c.twI w) j (c.sd w))
    (hact : ∀ g x, eF (D.nexp.actG (c.twI w) j (c.sd w) g x) = actG S (c.twI w) j (c.sd w) rho chi g (eF x)) :
    ∃ e : S.WL j →ₛₗ[c.embW w] FractionRing (c.Oe w) ⊗[D.ntw.O (c.twI w)] D.nexp.Fm (c.twI w) j (c.sd w),
      Function.Injective e ∧ Submodule.span (FractionRing (c.Oe w)) (Set.range e) = ⊤ ∧
      (∀ (n : ℕ) (a : Fin n → D.what₂.LL) (f : Fin n → FmK S j),
        e (∑ k, a k • (show ↥(S.A j).WK from f k).1) =
          ∑ k, c.embW w (a k) ⊗ₜ[D.ntw.O (c.twI w)] eF.symm ((1 : KB S (c.twI w) (c.sd w)) ⊗ₜ[S.Ks] f k)) ∧
      (∀ (s : S.G) (x : S.WL j), e ((((S.A j).chi s)⁻¹ : D.what₂.LLˣ).val • (S.A j).ρ s x) =
        ext (D.ntw.O (c.twI w)) (FractionRing (c.Oe w))
          ((D.nexp.actG (c.twI w) j (c.sd w) (S.eG s)).toLinearMap) (e x)) := by sorry
