-- Prove2me | Theorems.hex_4f.hex_89.Thm_UpperTheory_V_AlgebraTools_le_of_detIdeal_le
-- name    : UpperTheory.V.AlgebraTools.le_of_detIdeal_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:44:36.712635+00:00
-- url     : https://prove2.me/theorems/4f899102-b540-55e2-aaa6-e9fdd9aff24c
-- title:
--   Algebra Tools: le of det Ideal le
-- statement:
--   The Algebra Tools construction uses the le of det Ideal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetLocus.lean#L10-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetLocus.lean#L10-L58

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_26.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetMin
import Definitions.hex_a8.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetDim
import Definitions.hex_40.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetAdj
import Definitions.hex_be.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.le_of_detIdeal_le :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) →
      ∀ Z : Ideal P, Z.IsPrime → relIdeal z m ≤ Z → (∃ j, m j ∉ Z) →
      ringKrullDim P ≤ ringKrullDim (P ⧸ Z) + (Fintype.card ι : ℕ) →
      ∀ Q : Ideal P, Q.IsPrime → detIdeal z m ≤ Q → Z ≤ Q := by sorry
