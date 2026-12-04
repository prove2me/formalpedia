-- Prove2me | Theorems.hex_84.hex_7c.Thm_GlobalTheory_Mem_Col2_IdxExZeroQ_parL_self
-- name    : GlobalTheory.Mem.Col2.IdxExZeroQ.parL_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:07:50.981401+00:00
-- url     : https://prove2.me/theorems/847c1bf0-cc93-5854-9b21-ef32382a5bc4
-- title:
--   Idx Ex Zero Q: par L self
-- statement:
--   The Idx Ex Zero Q construction uses the par L self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelStepZeroAtTwistPrimeFull.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelStepZeroAtTwistPrimeFull.lean#L11-L17

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_ab.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxExZeroQ
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.Mem.Col2.IdxExZeroQ.parL_self (q kj n c : ℕ) (h : n ≤ kj) : LocE.parL P q kj n c = stdAt E (n + c) P := by sorry
