-- Prove2me | Theorems.hex_85.hex_b1.Thm_GlobalTheory_LevelHecke_MovePair_ld_lattice
-- name    : GlobalTheory.LevelHecke.MovePair.ld_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:06:37.114149+00:00
-- url     : https://prove2.me/theorems/85b1c3a9-6744-5ae7-b021-7e2e758e1c81
-- title:
--   Move Pair: ld lattice
-- statement:
--   The Move Pair construction uses the ld lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassPairMovedOfMultipliesLocalFunctional.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassPairMovedOfMultipliesLocalFunctional.lean#L88-L91

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_9b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemLatticeOfMemCompletionStatement
import Definitions.hex_49.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLatticesStatement
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.MovePair
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}

theorem GlobalTheory.LevelHecke.MovePair.ld_lattice (c : (D.mem u).C.cls i) : Submodule.IsLattice D.host.E (Ld D u i hi c) := by sorry
