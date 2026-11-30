-- Prove2me | Theorems.hex_8d.hex_46.Thm_UpperTheory_V_AlgebraTools_splitAlg_basis
-- name    : UpperTheory.V.AlgebraTools.splitAlg_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:15:29.424974+00:00
-- url     : https://prove2.me/theorems/8d463f9b-e52b-449b-9f8d-33771267c85a
-- title:
--   Algebra Tools: split Alg basis
-- statement:
--   The Algebra Tools construction uses the split Alg basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/SpBasis.lean#L29-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/SpBasis.lean#L29-L90

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
import Definitions.hex_b2.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SpStep
import Definitions.hex_cd.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SpBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.splitAlg_basis :
    ∀ (n : ℕ) (R : Type) [CommRing R] (P : Polynomial R), P.Monic → P.natDegree = n →
      (∃ b : Module.Basis (∀ i : Fin n, Fin (n - i)) R (SplitAlg P n), ∀ c, b c = ∏ i, SplitAlg.root P n i ^ (c i : ℕ)) ∧
      Fintype.card (∀ i : Fin n, Fin (n - i)) = n.factorial := by sorry
