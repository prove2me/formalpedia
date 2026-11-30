-- Prove2me | Theorems.hex_d5.hex_9c.Thm_GlobalTheory_VacUnique_exists_decomp
-- name    : GlobalTheory.VacUnique.exists_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:05:26.558397+00:00
-- url     : https://prove2.me/theorems/d59cd25c-b60d-561f-9c05-3545f9ee234b
-- title:
--   Vac Unique: exists decomp
-- statement:
--   The Vac Unique construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ApplyAddInfRat.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ApplyAddInfRat.lean#L33-L44

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDualStatement
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SpanRealProjectionRationalPointsEqTop
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_b3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPointStatement
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefiniteStatement
import Definitions.hex_d6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationaStatement
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLatticeStatement
import Definitions.hex_c6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotLinearIndependentStatement
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalPointsFinitePartSelfDualLatticeIffStatement
import Definitions.hex_de.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinatesStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
noncomputable section
open GlobalTheory GlobalTheory.VacUnique
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.VacUnique.exists_decomp (h : Chart θ σ) {Λ : AddSubgroup (WO S T)}
    (h2 : ∀ γ : WO S T, γ.map (infPart D) = 0 → ∃ ρ ∈ ratL T S, ∃ u ∈ Λ, (γ - ρ - u).map (finPart D) = 0)
    (w : WO S T) : ∃ γ z, ∃ u ∈ Λ, w = ratW T S γ + (iotaW σ T S z + u) := by sorry
