-- Prove2me | Theorems.hex_92.hex_ee.Thm_GlobalTheory_Mem_ColAd_continuous_lT
-- name    : GlobalTheory.Mem.ColAd.continuous_lT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:34:01.7302+00:00
-- url     : https://prove2.me/theorems/92eeddca-166e-514b-bc77-35fd3d604233
-- title:
--   Col Ad: continuous l T
-- statement:
--   The Col Ad construction uses the continuous l T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EventuallyCongOne.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EventuallyCongOne.lean#L66-L76

import Mathlib
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulAntiOfUnitary
import Definitions.hex_0c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexFormsFiniteDimensional
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta Formalism.MainNotions.StandardLattice GlobalTheory.Mem.Th Filter Topology
open Formalism.IndefR.Lev (finE swapAE EAf)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColAd
variable {ι : Type} [Fintype ι] {n : ℕ} (G : ι → Matrix (Fin n) (Fin n) ℂ)

theorem GlobalTheory.Mem.ColAd.continuous_lT (lam : ι → DomWeight n) [FiniteDimensional ℂ (ValC G lam)] (l : (Frames G → ℂ) →ₗ[ℂ] ℂ) {F : Frames G → ℂ}
    (hF : F ∈ ValC G lam) {X : Type} [TopologicalSpace X] {u : X → ι → GL (Fin n) ℂ}
    (hu : ∀ τ, Continuous fun x => (u x τ : Matrix (Fin n) (Fin n) ℂ)) : Continuous fun x => l (lT G (u x) F) := by sorry
