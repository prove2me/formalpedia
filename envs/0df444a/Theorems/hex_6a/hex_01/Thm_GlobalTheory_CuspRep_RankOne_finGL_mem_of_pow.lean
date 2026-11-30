-- Prove2me | Theorems.hex_6a.hex_01.Thm_GlobalTheory_CuspRep_RankOne_finGL_mem_of_pow
-- name    : GlobalTheory.CuspRep.RankOne.finGL_mem_of_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:27:59.146511+00:00
-- url     : https://prove2.me/theorems/6a0162a1-e7ba-4f0b-afc5-a33f6592a135
-- title:
--   Rank One: fin GL mem of pow
-- statement:
--   The Rank One construction uses the fin GL mem of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinGLMemOfPow.lean#L177-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinGLMemOfPow.lean#L177-L193

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.RankOne.finGL_mem_of_pow (π : CuspSub E 1) (k : GL (Fin 1) (Af E)) {n : ℕ} (hn : 0 < n)
    (h : finGL E 1 k ^ n ∈ scal π) : finGL E 1 k ∈ scal π := by sorry
