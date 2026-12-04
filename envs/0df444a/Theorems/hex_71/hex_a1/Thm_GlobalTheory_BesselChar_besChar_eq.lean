-- Prove2me | Theorems.hex_71.hex_a1.Thm_GlobalTheory_BesselChar_besChar_eq
-- name    : GlobalTheory.BesselChar.besChar_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:02:29.887579+00:00
-- url     : https://prove2.me/theorems/71a14ccb-f4f3-5601-9710-6ea66d65fa37
-- title:
--   Bessel Char: bes Char eq
-- statement:
--   The Bessel Char construction uses the bes Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselCharacterGenericCharacterLaws.lean#L326-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselCharacterGenericCharacterLaws.lean#L326-L341

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.BesselChar.besChar_eq (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A B ι) (g : GA D B)
    (T : Matrix (Fin d.ρ) (Fin d.ρ) (AE D)) (b : Fin d.ρ → AE D)
    (hT : Formalism.L2.Theta.mt B g *ₘ d.e.map (incA D) = d.e.map (incA D) + d.e.map (incA D) *ₘ T)
    (hb : Formalism.L2.Theta.mt B g *ᵥ ratV d.z = ratV d.z + d.e.map (incA D) *ᵥ b) :
    besChar ψ d g = ψ (Algebra.trace (AF D.host.F) (AE D) (superSum (fun i => incA D (d.c i)) T b)) := by sorry
