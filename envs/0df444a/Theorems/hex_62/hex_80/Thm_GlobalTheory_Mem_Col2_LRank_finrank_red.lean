-- Prove2me | Theorems.hex_62.hex_80.Thm_GlobalTheory_Mem_Col2_LRank_finrank_red
-- name    : GlobalTheory.Mem.Col2.LRank.finrank_red
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:49:24.286118+00:00
-- url     : https://prove2.me/theorems/6280834f-f911-5d82-972e-158d45605e6d
-- title:
--   LRank: finrank red
-- statement:
--   The LRank construction uses the finrank red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimeLevelStructureDataRanksModPrime.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimeLevelStructureDataRanksModPrime.lean#L51-L63

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLevelStructureDataRanksModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LRank
set_option maxHeartbeats 800000

theorem GlobalTheory.Mem.Col2.LRank.finrank_red {E : Type} [Field E] [NumberField E] {n : ℕ} (N : Submodule (𝓞 E) (Fin n → E))
    (hN : Submodule.IsLattice E N) (P : HeightOneSpectrum (𝓞 E)) :
    Module.finrank (Res P) (TDat.Red N P) = n := by sorry
