-- Prove2me | Theorems.hex_b4.hex_16.Thm_GlobalTheory_Mem_ColAd_isAutFunDef_of
-- name    : GlobalTheory.Mem.ColAd.isAutFunDef_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:34:25.798419+00:00
-- url     : https://prove2.me/theorems/b416cad9-4cfc-5bfa-9a8d-04b35ebdde09
-- title:
--   Col Ad: is Aut Fun Def of
-- statement:
--   The Col Ad construction uses the is Aut Fun Def of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EventuallyCongOne.lean#L272-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EventuallyCongOne.lean#L272-L298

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
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D) {n : ℕ} (hn : V.rank = n) {ι : Type} (t : ι ≃ D.what₂.Tau)
variable {V}

theorem GlobalTheory.Mem.ColAd.isAutFunDef_of [Fintype ι] (hθ : IsInfFam θ) (G : ι → Matrix (Fin n) (Fin n) ℂ) (lam : ι → DomWeight n)
    [FiniteDimensional ℂ (ValC G lam)] (Φ : GA D V → Frames G → ℂ) (h1 : ∀ g, Φ g ∈ ValC G lam)
    (h2 : ∀ γ ∈ GQ V, ∀ g, lT G (infN θ V hn t γ) (Φ (γ * g)) = Φ g) (h3 : ∀ᶠ κ in 𝓝 (1 : GA D V), ∀ g, Φ (g * κ) = Φ g)
    (h4 : ∀ k ∈ GinfC V, ∀ g, Φ (g * k) = Φ g) (l : (Frames G → ℂ) →ₗ[ℂ] ℂ) :
    IsAutFunDef V fun g => l (lT G (infN θ V hn t g) (Φ g)) := by sorry
