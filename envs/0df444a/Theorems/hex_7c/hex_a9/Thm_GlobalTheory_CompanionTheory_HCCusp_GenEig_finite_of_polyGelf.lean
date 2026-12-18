-- Prove2me | Theorems.hex_7c.hex_a9.Thm_GlobalTheory_CompanionTheory_HCCusp_GenEig_finite_of_polyGelf
-- name    : GlobalTheory.CompanionTheory.HCCusp.GenEig.finite_of_polyGelf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:38:59.507806+00:00
-- url     : https://prove2.me/theorems/7ca91855-4424-5b43-aad4-fdd16a94f077
-- title:
--   Gen Eig: finite of poly Gelf
-- statement:
--   The Gen Eig construction uses the finite of poly Gelf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CasimirAnnihilatedCuspFormsFiniteDimensional.lean#L162-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CasimirAnnihilatedCuspFormsFiniteDimensional.lean#L162-L197

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_36.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IteratedDerivOneP
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_b5.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CasimirAnnihilatedCuspFormsFiniteDimensional
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCCusp GlobalTheory.CompanionTheory.HCCusp.GenEig
open GlobalTheory.Cusp GlobalTheory.Mem.AutSpace GlobalTheory.SmoothForms
variable {D : D7} {θ : GlobalTheory.Mem.Th.InfF D} {V : HSp D}

theorem GlobalTheory.CompanionTheory.HCCusp.GenEig.finite_of_polyGelf : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ → ∀ (V : HSp D) (U : Subgroup (GA D V)), IsOpen (U : Set (GA D V)) → ∀ (ε : D.what₂.Tau → Fin V.rank → Bool) (fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), IsFrameFam V ε fr → ∀ (W : D.what₂.Tau → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)] [∀ τ, FiniteDimensional ℂ (W τ)] (ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ)), (∀ τ, IsContRep (ρ τ)) → ∀ A : D.what₂.Tau → List ℂ, FiniteDimensional ℂ (Submodule.span ℂ {φ : GA D V → ℂ | IsAutFunSm θ V φ ∧ (∀ u ∈ U, u ∈ GfC V → ∀ g, φ (g * u) = φ g) ∧ (∀ τ, HasTypeAt θ V τ (ε τ) (fr τ) (ρ τ) φ) ∧ IsCuspFun V φ ∧ ∀ τ, (A τ).foldr (fun a f => gelf θ V τ 1 f - a • f) φ = 0}) := by sorry
