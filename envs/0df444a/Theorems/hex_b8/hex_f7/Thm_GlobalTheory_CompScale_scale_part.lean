-- Prove2me | Theorems.hex_b8.hex_f7.Thm_GlobalTheory_CompScale_scale_part
-- name    : GlobalTheory.CompScale.scale_part
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:38:18.163485+00:00
-- url     : https://prove2.me/theorems/b8f7c7ad-d5d5-5be8-b3ee-c1581813910b
-- title:
--   Comp Scale: scale part
-- statement:
--   The Comp Scale construction uses the scale part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BasedFlagPairLatticeContainment.lean#L189-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BasedFlagPairLatticeContainment.lean#L189-L250

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_db.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEq
import Definitions.hex_c3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotallyPositiveOrthogonalOfTwoFlagExtendedSpacesStatement
import Definitions.hex_7a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalDecompositionLocalNondegenerateStatement
import Definitions.hex_c7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletionLatticeInfOrthEqOrthPartStatement
import Definitions.hex_2b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNatSmulMemOfMemSpan
import Definitions.hex_9f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasedFlagPairLatticeContainment
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CompScale
variable {D : D7}

theorem GlobalTheory.CompScale.scale_part : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ Λ₀ : LV D, Submodule.IsLattice D.host.E Λ₀ → ∃ d : ℕ, 0 < d ∧ ∀ Λ : LV D, Submodule.IsLattice D.host.E Λ → (∀ p, ∃ h ∈ (FP p).UW0, LocNG.img h (lattice₂ D Z.M p Λ₀) = lattice₂ D Z.M p Λ) → ∀ x ∈ Λ, ∀ y ∈ Λ, (d : D.host.E) * (VS D).hT x y ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E) := by sorry
