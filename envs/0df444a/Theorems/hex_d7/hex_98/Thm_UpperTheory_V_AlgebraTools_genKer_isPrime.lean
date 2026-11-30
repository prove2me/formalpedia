-- Prove2me | Theorems.hex_d7.hex_98.Thm_UpperTheory_V_AlgebraTools_genKer_isPrime
-- name    : UpperTheory.V.AlgebraTools.genKer_isPrime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:10:19.47726+00:00
-- url     : https://prove2.me/theorems/d798e647-10c9-5cb2-8487-fede7b6008c0
-- title:
--   Algebra Tools: gen Ker is Prime
-- statement:
--   The Algebra Tools construction uses the gen Ker is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetKerPrime.lean#L8-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetKerPrime.lean#L8-L65

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_8d.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetChartPrime
import Definitions.hex_ae.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.genKer_isPrime :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) →
      ∀ c : ι, (genKer z m c).IsPrime ∧ detIdeal z m ≤ genKer z m c := by sorry
