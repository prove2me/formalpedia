-- Prove2me | Theorems.hex_c7.hex_57.Thm_GlobalTheory_TieStd_sum_castLE_of_zero
-- name    : GlobalTheory.TieStd.sum_castLE_of_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:13:53.307595+00:00
-- url     : https://prove2.me/theorems/c75723a7-80e8-5978-978e-16199b69d42e
-- title:
--   Tie Std: sum cast LE of zero
-- statement:
--   The Tie Std construction uses the sum cast LE of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIsotropicFlagLeviLeLeviSubgroup.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIsotropicFlagLeviLeLeviSubgroup.lean#L9-L14

import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTSubmatrixMul
import Definitions.hex_61.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIsotropicFlagLeviLeLeviSubgroup
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped TensorProduct
open GlobalTheory GlobalTheory.TieStd

theorem GlobalTheory.TieStd.sum_castLE_of_zero {M : Type*} [AddCommMonoid M] {m s : ℕ} (hm : m ≤ s) (g : Fin s → M)
    (hg : ∀ i : Fin s, m ≤ i.val → g i = 0) : ∑ i : Fin s, g i = ∑ i : Fin m, g (Fin.castLE hm i) := by sorry
