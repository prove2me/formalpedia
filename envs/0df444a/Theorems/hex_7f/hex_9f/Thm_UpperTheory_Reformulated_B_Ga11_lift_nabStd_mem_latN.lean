-- Prove2me | Theorems.hex_7f.hex_9f.Thm_UpperTheory_Reformulated_B_Ga11_lift_nabStd_mem_latN
-- name    : UpperTheory.Reformulated.B.Ga11.lift_nabStd_mem_latN
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T14:02:28.489542+00:00
-- url     : https://prove2.me/theorems/7f9f59e6-5fcf-5291-9d24-5d1b4dfcde87
-- title:
--   Ga11: lift nab Std mem lat N
-- statement:
--   The Ga11 construction uses the lift nab Std mem lat N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LiftNabStdMemLatN.lean#L48-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LiftNabStdMemLatN.lean#L48-L105

import Mathlib
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_59.hex_24.Def_Formalism_PieriBlockIdeals_BlockIdealBound5Derived
import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_96.hex_05.Def_Formalism_PieriBlockIdeals_BranchingBoundLastGradedOneRow
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_a7.hex_8a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormIntegersLeOne
import Definitions.hex_4e.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightedHomogeneousMap
import Definitions.hex_90.hex_a6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SemilinearLatticeMem
import Definitions.hex_8f.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LiftNabStdMemLatN
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_0b.hex_fb.Thm_P2M_PI_TCS_Tr_localization__37c301173ff3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ga11.lift_nabStd_mem_latN :
    ∀ (K : Type) [inst : Field K] [inst_1 : NumberField K] (l : ℕ)
    [inst_2 : Fact (Nat.Prime l)] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (e0 : K →+* PadicAlgCl l) (ι : Type) [inst_3 : Fintype ι] [DecidableEq ι] (n : ℕ) (lam : ι → Formalism.BasicNotions.DomWeight n)
    (lamW : ι → ℕ → ℕ) (c : ι → ℤ) (F : GlobalTheory.ExpFrame.Frame l ι n)
    (Φ : ↥(Formalism.L2.DIV.VV K lam) →ₛₗ[e0] Formalism.CohomologicalDescent.DepthNonnegative.NablaT (PadicAlgCl l) n lamW),
    GlobalTheory.FrameRead.AtPlace w e0 →
      Function.Injective (⇑F.emb : F.O → PadicAlgCl l) →
        (∀ (x : K),
            ‖(e0 : K → PadicAlgCl l) x‖ ≤ (1 : ℝ) → (e0 : K → PadicAlgCl l) x ∈ Set.range (⇑F.emb : F.O → PadicAlgCl l)) →
          GlobalTheory.FrameRead.Shift lam lamW c →
            GlobalTheory.FrameRead.IsPhi e0 lam lamW Φ →
              ∀ (v : ↥(Formalism.L2.DIV.VV K lam)),
                (↑v : Formalism.L2.DIV.Pol K ι n) ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.L2.DIV.nabStd K lam) →
                  (Φ : ↥(Formalism.L2.DIV.VV K lam) → Formalism.CohomologicalDescent.DepthNonnegative.NablaT (PadicAlgCl l) n lamW) v ∈
                    F.latN
                      lamW := by sorry
