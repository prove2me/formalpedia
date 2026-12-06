-- Prove2me | Theorems.hex_c4.hex_29.Thm_GlobalTheory_Mem_Col2_TC_GLev0_latS_iff
-- name    : GlobalTheory.Mem.Col2.TC.GLev0.latS_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:01:24.3027+00:00
-- url     : https://prove2.me/theorems/c429a6d0-b1de-53c1-b330-fc614fdbf6ae
-- title:
--   GLev0: lat S iff
-- statement:
--   The GLev0 construction uses the lat S iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L352-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L352-L367

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)

theorem GlobalTheory.Mem.Col2.TC.GLev0.latS_iff {u : B.Word} {L : Submodule (𝓞 B.host.E) (Fin (B.R.N 0) → B.host.E)}
    (hL : ∀ x, x ∈ L ↔ x ∈ baseL B (B.R.N 0) (X.piT u)) {i : Fin 2} {v : HeightOneSpectrum (𝓞 B.host.F)}
    (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal) (y : Fin (B.R.N 0) → B.host.E ⊗[B.host.F] v.adicCompletion B.host.F) :
    y ∈ latS (F := B.host.F) (v.adicCompletion B.host.F) (intV B.host.E v) L ↔ ∀ b, y b ∈ intV B.host.E v := by sorry
