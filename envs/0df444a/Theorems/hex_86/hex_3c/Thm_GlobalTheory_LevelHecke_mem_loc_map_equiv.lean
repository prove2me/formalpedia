-- Prove2me | Theorems.hex_86.hex_3c.Thm_GlobalTheory_LevelHecke_mem_loc_map_equiv
-- name    : GlobalTheory.LevelHecke.mem_loc_map_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:00:17.349331+00:00
-- url     : https://prove2.me/theorems/863ca514-c145-529a-ae9e-518b64fd0f6c
-- title:
--   Level Hecke: mem loc map equiv
-- statement:
--   The Level Hecke construction uses the mem loc map equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpwardLevelMoveIncidenceOfPairs.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpwardLevelMoveIncidenceOfPairs.lean#L14-L18

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_03.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassLatticeSupPrimeDualLocalizationEqStatement
import Definitions.hex_4d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardLevelMoveIncidenceOfPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke
variable {R V k W W' : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

theorem GlobalTheory.LevelHecke.mem_loc_map_equiv (res : R →+* k) (g : V ≃ₗ[R] V) (M : Submodule R V) (y : V) :
    y ∈ loc res (M.map (g : V →ₗ[R] V)) ↔ g.symm y ∈ loc res M := by sorry
