-- Prove2me | Theorems.hex_9a.hex_03.Thm_Formalism_HermitianLatticesTheory_exampleZ_inf
-- name    : Formalism.HermitianLatticesTheory.exampleZ_inf
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:03:48.024235+00:00
-- url     : https://prove2.me/theorems/9a0343ce-4e4b-46a2-bee4-46acf5d63591
-- title:
--   Hermitian Lattices Theory: example Z inf
-- statement:
--   The Hermitian Lattices Theory construction uses the example Z inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/ExampleZ.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/ExampleZ.lean#L45-L46

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_59.hex_94.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ExampleZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLatticesTheory

theorem Formalism.HermitianLatticesTheory.exampleZ_inf : (1 : Submodule ℤ ℚ) ⊓ Submodule.span ℤ {(2 : ℚ)} =
    Submodule.span ℤ {(2 : ℚ)} := by sorry
