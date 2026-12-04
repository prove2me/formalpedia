-- Prove2me | Theorems.hex_ab.hex_dc.Thm_GlobalTheory_DetSelfDual_exists_max_det
-- name    : GlobalTheory.DetSelfDual.exists_max_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:09.844983+00:00
-- url     : https://prove2.me/theorems/abdca703-f961-5f7a-91b2-d7b45148a44c
-- title:
--   Det Self Dual: exists max det
-- statement:
--   The Det Self Dual construction uses the exists max det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L109-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean#L109-L129

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetSelfDual
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.DetSelfDual.exists_max_det {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) (P : HeightOneSpectrum (𝓞 E)) :
    ∃ B : Matrix (Fin n) (Fin n) E, (∀ j, B.col j ∈ N) ∧ B.det ≠ 0 ∧
      ∀ C : Matrix (Fin n) (Fin n) E, (∀ j, C.col j ∈ N) → P.valuation E C.det ≤ P.valuation E B.det := by sorry
