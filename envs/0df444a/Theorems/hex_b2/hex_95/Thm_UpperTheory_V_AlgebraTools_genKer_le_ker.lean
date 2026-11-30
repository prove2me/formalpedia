-- Prove2me | Theorems.hex_b2.hex_95.Thm_UpperTheory_V_AlgebraTools_genKer_le_ker
-- name    : UpperTheory.V.AlgebraTools.genKer_le_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:07:49.271462+00:00
-- url     : https://prove2.me/theorems/b2956021-e054-53de-a52a-65a4f436e656
-- title:
--   Algebra Tools: gen Ker le ker
-- statement:
--   The Algebra Tools construction uses the gen Ker le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetKerLe.lean#L8-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetKerLe.lean#L8-L80

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_f8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DetLocus
import Definitions.hex_8d.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetChartPrime
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetKerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.genKer_le_ker :
    ∀ (P : Type) [CommRing P] [IsRegularLocalRing P] (ι : Type) [Fintype ι] [DecidableEq ι] (z : Matrix ι ι P) (m : ι → P),
      CotInd P (Sum.elim (fun ij : ι × ι => z ij.1 ij.2) m) →
      ∀ (c : ι) (D : Type) [CommRing D] [IsLocalRing D] (φ : P →+* D) [IsLocalHom φ] (l : ι → D),
      l c = 1 → (z.map φ).mulVec l = 0 → (∀ j, φ (m j) = l j * φ (m c)) → genKer z m c ≤ RingHom.ker φ := by sorry
