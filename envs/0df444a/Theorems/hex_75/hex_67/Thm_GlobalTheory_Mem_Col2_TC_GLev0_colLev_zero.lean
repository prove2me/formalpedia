-- Prove2me | Theorems.hex_75.hex_67.Thm_GlobalTheory_Mem_Col2_TC_GLev0_colLev_zero
-- name    : GlobalTheory.Mem.Col2.TC.GLev0.colLev_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:11:38.539579+00:00
-- url     : https://prove2.me/theorems/75675532-8f45-585c-a250-d442a14f38d5
-- title:
--   GLev0: col Lev zero
-- statement:
--   The GLev0 construction uses the col Lev zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L280-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L280-L283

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

theorem GlobalTheory.Mem.Col2.TC.GLev0.colLev_zero (w : (B.primes X).vGs) : colLev I.Ch 0 w =
    ⟨HX (𝓞 B.host.E ⧸ w.1.asIdeal) (B.R.N 0) B.R.k B.R.t 0,
      lamX (I.Ch.psi0 w) (extChi fun s => I.Ch.chi s w) (B.R.N 0) B.R.k B.R.m B.R.t 0⟩ := by sorry
