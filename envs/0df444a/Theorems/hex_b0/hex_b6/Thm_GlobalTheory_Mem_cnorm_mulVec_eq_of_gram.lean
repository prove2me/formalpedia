-- Prove2me | Theorems.hex_b0.hex_b6.Thm_GlobalTheory_Mem_cnorm_mulVec_eq_of_gram
-- name    : GlobalTheory.Mem.cnorm_mulVec_eq_of_gram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:50:40.477459+00:00
-- url     : https://prove2.me/theorems/b0b6a324-b6af-520e-9575-3e7e40c51fb3
-- title:
--   Mem: cnorm mul Vec eq of gram
-- statement:
--   The Mem construction uses the cnorm mul Vec eq of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRestrictedFrames.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRestrictedFrames.lean#L15-L31

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_f0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRestrictedFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.cnorm_mulVec_eq_of_gram {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (M : Matrix ι μ ℂ) (N : Matrix κ μ ℂ) (h : Mᴴ * M = Nᴴ * N) (u : μ → ℂ) :
    Formalism.HermitianLatticesTheory.cnorm (M.mulVec u) = Formalism.HermitianLatticesTheory.cnorm (N.mulVec u) := by sorry
