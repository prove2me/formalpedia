-- Prove2me | Theorems.hex_80.hex_f3.Thm_GlobalTheory_Unfold_mass_genus_local_weights
-- name    : GlobalTheory.Unfold.mass_genus_local_weights
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:01.631705+00:00
-- url     : https://prove2.me/theorems/80f3c931-8251-5512-b6f3-8531d6d90dfb
-- title:
--   Unfold: mass genus local weights
-- statement:
--   The Unfold construction uses the mass genus local weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassGenusLocalDataProductLocalWeights.lean#L26-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassGenusLocalDataProductLocalWeights.lean#L26-L56

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemH0sub
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_ae.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplementUnitaryMulActionLocalInnerDatumStatement
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusRestrictedProductStatement
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFixingIsometriesEmbedProdLocalUnitaryStatement
import Definitions.hex_3b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalLatticeOverLocalInnerDataStatement
import Definitions.hex_5a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFixingIsometryExtPreservesCompletionsAeStatement
import Definitions.hex_19.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDoubleCosetsRationalLocalLatticeStabilizerStatement
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteRationalIsometriesFixingFramesConjStabilizStatement
import Definitions.hex_92.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalLatticeStabilisersCommensurableAlmostEverywStatement
import Definitions.hex_d4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMassEqSumOverRationalGroupOrbitsStatement
import Definitions.hex_8e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusLocalDataProductLocalWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HL
open GlobalTheory GlobalTheory.Unfold

theorem GlobalTheory.Unfold.mass_genus_local_weights : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ d0 : Dat Z FP, (∀ p, ∃ τ, LocNG.IsTermOver (FP p) (d0 p) τ) → (∃ Λ₀ : LV D, Submodule.IsLattice D.host.E Λ₀ ∧ {p | ¬ ∃ τ, LocNG.IsTermOver (FP p) (d0 p) τ ∧ τ.abelian₂ = lattice₂ D Z.M p Λ₀}.Finite) → ∃ V1 : ℝ, 0 < V1 ∧ ∀ d : Dat Z FP, (∀ p, ∃ τ, LocNG.IsTermOver (FP p) (d p) τ) → {p | d p ≠ d0 p}.Finite → massA F F' d = ENNReal.ofReal (V1 * ∏ᶠ p, LocNG.Datum.wt (d0 p) (d p)) := by sorry
