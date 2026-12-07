-- Prove2me | Theorems.hex_ae.hex_ee.Thm_GlobalTheory_T_stable_twisted_orbital_unit_almost_all
-- name    : GlobalTheory.T.stable_twisted_orbital_unit_almost_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:20:40.346508+00:00
-- url     : https://prove2.me/theorems/aeee0864-4abd-5c73-8b74-47cd581da9b3
-- title:
--   T: stable twisted orbital unit almost all
-- statement:
--   The T construction uses the stable twisted orbital unit almost all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalUnitAlmostAllStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalUnitAlmostAllStatement.lean#L9-L11

import Mathlib
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_bc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAllStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stable_twisted_orbital_unit_almost_all : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (P : E[X]), P ∈ Ell E n →
  ∀ᶠ w in (cofinite : Filter (Pl E)), stTw n w (atPl w P) ((GlobalTheory.LFun.KGL w n : Set (GLw n w)).indicator 1) = 1 := by sorry
