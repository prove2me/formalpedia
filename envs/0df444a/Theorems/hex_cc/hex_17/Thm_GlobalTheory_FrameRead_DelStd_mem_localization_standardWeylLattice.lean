-- Prove2me | Theorems.hex_cc.hex_17.Thm_GlobalTheory_FrameRead_DelStd_mem_localization_standardWeylLattice
-- name    : GlobalTheory.FrameRead.DelStd.mem_localization_standardWeylLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T22:46:49.815061+00:00
-- url     : https://prove2.me/theorems/cc17361c-da77-5afd-9478-e3cc06b79e15
-- title:
--   Del Std: mem localization standard Weyl Lattice
-- statement:
--   The Del Std construction uses the mem localization standard Weyl Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalisedStandardWeylOfLiftMem.lean#L137-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalisedStandardWeylOfLiftMem.lean#L137-L194

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneIffIntegralAtPadicEmbeddingPlaceStatement
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralWeylBasisSpanningAllRingsStatement
import Definitions.hex_51.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylLatticeAddIffDetPowMulStatement
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
import Definitions.hex_cf.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalisedStandardWeylOfLiftMem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_0b.hex_fb.Thm_P2M_PI_TCS_Tr_localization__37c301173ff3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameRead GlobalTheory.FrameRead.DelStd

theorem GlobalTheory.FrameRead.DelStd.mem_localization_standardWeylLattice : ∀ (K : Type) [Field K] [NumberField K] (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 K)) (e0 : K →+* PadicAlgCl l) (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (lam : ι → DomWeight n) (lamW : ι → ℕ → ℕ) (c : ι → ℤ) (F : Frame l ι n) (Φ : VV K lam →ₛₗ[e0] NablaT (PadicAlgCl l) n lamW), AtPlace w e0 → (∀ x : F.O, ‖F.emb x‖ ≤ 1) → Shift lam lamW c → IsPhi e0 lam lamW Φ → ∀ v : VV K lam, Φ v ∈ F.latD lamW → (v : Pol K ι n) ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (delStd K lam) := by sorry
