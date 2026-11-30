-- Prove2me | Theorems.hex_a0.hex_d0.Thm_UpperTheory_V_AlgebraTools_genKer_eq
-- name    : UpperTheory.V.AlgebraTools.genKer_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:29:42.493809+00:00
-- url     : https://prove2.me/theorems/a0d005a2-7a12-5c6b-825f-d05a247d3cc0
-- title:
--   Algebra Tools: gen Ker eq
-- statement:
--   The Algebra Tools construction uses the gen Ker eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetKerIndep.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetKerIndep.lean#L114-L119

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerLe
import Definitions.hex_8d.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetChartPrime
import Definitions.hex_ac.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.genKer_eq :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) →
      ∀ c d : ι, genKer z m c = genKer z m d := by sorry
