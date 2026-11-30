-- Prove2me | Theorems.hex_a8.hex_3a.Thm_UpperTheory_V_AlgebraTools_exists_least_prime_detIdeal
-- name    : UpperTheory.V.AlgebraTools.exists_least_prime_detIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:35:44.373776+00:00
-- url     : https://prove2.me/theorems/a83a7f0c-4982-5be1-bd52-42251cfbf330
-- title:
--   Algebra Tools: exists least prime det Ideal
-- statement:
--   The Algebra Tools construction uses the exists least prime det Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetMin.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetMin.lean#L11-L50

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerLe
import Definitions.hex_ae.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerPrime
import Definitions.hex_ac.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerIndep
import Definitions.hex_20.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetField
import Definitions.hex_26.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.exists_least_prime_detIdeal :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) → Nonempty ι →
      ∃ K : Ideal P, K.IsPrime ∧ detIdeal z m ≤ K ∧ ∀ Q : Ideal P, Q.IsPrime → detIdeal z m ≤ Q → K ≤ Q := by sorry
