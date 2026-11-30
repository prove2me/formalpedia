-- Prove2me | Theorems.hex_be.hex_f7.Thm_UpperTheory_V_AlgebraTools_dim_relIdeal_le
-- name    : UpperTheory.V.AlgebraTools.dim_relIdeal_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:55:15.075865+00:00
-- url     : https://prove2.me/theorems/bef73461-4477-50dd-8a1b-b105f673a023
-- title:
--   Algebra Tools: dim rel Ideal le
-- statement:
--   The Algebra Tools construction uses the dim rel Ideal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetDim.lean#L18-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetDim.lean#L18-L89

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_d0.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotQuot
import Definitions.hex_a8.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.dim_relIdeal_le :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) →
      ringKrullDim (P ⧸ relIdeal z m) + (Fintype.card ι : ℕ) ≤ ringKrullDim P := by sorry
