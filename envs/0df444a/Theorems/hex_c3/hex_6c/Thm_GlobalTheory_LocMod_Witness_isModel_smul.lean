-- Prove2me | Theorems.hex_c3.hex_6c.Thm_GlobalTheory_LocMod_Witness_isModel_smul
-- name    : GlobalTheory.LocMod.Witness.isModel_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:28:17.931739+00:00
-- url     : https://prove2.me/theorems/c36c3de6-1a5b-5d0f-a412-76aa68eb9890
-- title:
--   Witness: is Model smul
-- statement:
--   The Witness construction uses the is Model smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean#L600-L611
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean#L600-L611

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)

theorem GlobalTheory.LocMod.Witness.isModel_smul {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] {FS : Frame k S.rank Y'} {FT : Frame k T.rank Y} {Tm : SB (Matrix Y Y' k) →ₗ[ℂ] (WO S T → ℂ)}
    (h : p.IsModel ψ FS FT Tm) (c : ℂ) : p.IsModel ψ FS FT (c • Tm) := by sorry
