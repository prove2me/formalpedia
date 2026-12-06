-- Prove2me | Theorems.hex_cd.hex_d8.Thm_GlobalTheory_Unfold_rhs_eq
-- name    : GlobalTheory.Unfold.rhs_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:14:26.490247+00:00
-- url     : https://prove2.me/theorems/cdd8b4c8-9fb3-570b-abbb-a03c8352e2ad
-- title:
--   Unfold: rhs eq
-- statement:
--   The Unfold construction uses the rhs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralSemidirectProductUnfolding.lean#L57-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralSemidirectProductUnfolding.lean#L57-L83

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_6f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralEqClosedSubgroupConjAverage
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumCompEqFinsumCardFiberMul
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldSumInvariantLeviConjStatement
import Definitions.hex_23.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetRelIndexInfConjConstStatement
import Definitions.hex_51.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexUnfoldSemidirectProductStatement
import Definitions.hex_92.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitCountParabolicUnfoldLeviStatement
import Definitions.hex_3d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSemidirectRepSurjectiveStatement
import Definitions.hex_c0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRelIndexNeZeroParabolicStatement
import Definitions.hex_32.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumFiberwiseOfFiniteSupportComplexStatement
import Definitions.hex_36.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralSemidirectProductUnfolding
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Unfold

theorem GlobalTheory.Unfold.rhs_eq (P M N : Type) [Group P] [Group M] [Group N] [TopologicalSpace M] (s : M →* P) (π : P →* M)
    (u : N →* P) (hs : ∀ m, π (s m) = m) (hinj : Function.Injective u) (hker : ∀ p, π p = 1 ↔ ∃ X, u X = p)
    (KP : Subgroup P) (KM : Subgroup M) (L : Subgroup N) (hsK : ∀ k ∈ KM, s k ∈ KP) (hπK : ∀ k ∈ KP, π k ∈ KM)
    (huK : ∀ X, u X ∈ KP ↔ X ∈ L) (γ : M) (F : P → ℂ) (hF : ∀ k ∈ KP, ∀ x, F (k⁻¹ * x * k) = F x) :
    twOrb (MonoidHom.id M) KM γ (fun m' => hint L (fun X => F ((u X)⁻¹ * s m' * u X))) =
      ∑ᶠ q : DoubleCoset.Quotient (twCent (MonoidHom.id M) γ : Set M) (KM : Set M),
        (((twCent (MonoidHom.id M) γ ⊓ KM.map (MulAut.conj (Quotient.out q)).toMonoidHom).relIndex
          (cptPart (twCent (MonoidHom.id M) γ)) : ℕ) : ℂ) *
        ∑ᶠ x : N ⧸ L, F ((s (Quotient.out q) * u (Quotient.out x))⁻¹ * s γ * (s (Quotient.out q) * u (Quotient.out x))) := by sorry
