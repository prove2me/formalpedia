-- Prove2me | Theorems.hex_c2.hex_cb.Thm_GlobalTheory_RootExch_Mirror_mirror
-- name    : GlobalTheory.RootExch.Mirror.mirror
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:16:47.268822+00:00
-- url     : https://prove2.me/theorems/c2cb83e1-f9c3-55b3-a7a3-06721f33ac2e
-- title:
--   Mirror: mirror
-- statement:
--   The Mirror construction uses the mirror property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryRootExchangeMirrorIdentity.lean#L84-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryRootExchangeMirrorIdentity.lean#L84-L130

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_02.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAdelicVectorDecompositionStatement
import Definitions.hex_00.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchangeStatement
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRootExchangeMirrorIdentity
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_BesselCompare_cA_inc
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.Mirror
open GlobalTheory.BesselCompare (mt_mul mt_one hA_add hA_smul hA_smul_right hA_vec cA_inc hD_swap_zero)
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.RootExch.Mirror.mirror : ∀ (D : D7) (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (d : BesselDatum A B ι) (ψ : AddChar (AF D.host.F) ℂ) (ε : AE D), IsSplitIdem D ε → ∀ (j : Fin d.ρ) (t₀ t : Fin A.rank → AE D) (b₀ k : GA D B), ε • t₀ = t₀ → cA D ε • t = t → IsK B (vecA B (dual d j.succ)) (iA ι t₀) b₀ → IsK B (vecA B (d.e j)) (iA ι t) k → SuppAt ε B k ∧ ∀ b ∈ ExGe d ε (j.1 + 2), b * (b₀ * k * b₀⁻¹) * b⁻¹ ∈ d.N ∧ SuppAt ε B (b * (b₀ * k * b₀⁻¹) * b⁻¹) ∧ d.psiN ψ (b * (b₀ * k * b₀⁻¹) * b⁻¹) = ψ (Algebra.trace (AF D.host.F) (AE D) (incA D d.θ * hA A t₀ t)) := by sorry
