-- Prove2me | Theorems.hex_49.hex_1d.Thm_Formalism_L2_Col_ocbA_res_om
-- name    : Formalism.L2.Col.ocbA_res_om
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:11:22.773481+00:00
-- url     : https://prove2.me/theorems/491d9c25-0195-5a85-b7e4-6ed0a37c4e31
-- title:
--   Col: ocb A res om
-- statement:
--   The Col construction uses the ocb A res om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionExistsInLatticeStabilizerHolds.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionExistsInLatticeStabilizerHolds.lean#L132-L138

import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ocbA_res_om {k L : Type} [CommRing k] [Field L] {a b : ℕ} (h : (Fin b → k) ≃ₗ[k] (Fin b → k)) (Φ : Loc.SF k L a b)
    (x : (Fin a → k) →ₗ[k] (Fin b → k)) :
    Loc.om (fun _ => (1 : L)) (fun _ => (0 : ℤ)) 1 (LinearEquiv.refl k (Fin a → k)) h Φ x = Φ (h.symm.toLinearMap ∘ₗ x) := by sorry
