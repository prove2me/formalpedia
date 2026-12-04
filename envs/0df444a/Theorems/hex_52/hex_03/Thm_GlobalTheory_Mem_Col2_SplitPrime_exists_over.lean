-- Prove2me | Theorems.hex_52.hex_03.Thm_GlobalTheory_Mem_Col2_SplitPrime_exists_over
-- name    : GlobalTheory.Mem.Col2.SplitPrime.exists_over
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:14:03.685924+00:00
-- url     : https://prove2.me/theorems/52037efc-66ee-5f34-ae8f-3a05a8a83ab8
-- title:
--   Split Prime: exists over
-- statement:
--   The Split Prime construction uses the exists over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeOverSplitNotMemConj.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeOverSplitNotMemConj.lean#L22-L34

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeOverSplitNotMemConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped BigOperators
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.SplitPrime

theorem GlobalTheory.Mem.Col2.SplitPrime.exists_over (K : Type*) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ 𝔭.asIdeal := by sorry
