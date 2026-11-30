-- Prove2me | Theorems.hex_56.hex_8d.Thm_UpperTheory_V_K_tensSurj
-- name    : UpperTheory.V.K.tensSurj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:24:22.644485+00:00
-- url     : https://prove2.me/theorems/568dc8c0-9117-59b6-b597-c391deb544fa
-- title:
--   K: tens Surj
-- statement:
--   The K construction uses the tens Surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TensSurj.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TensSurj.lean#L27-L45

import Mathlib
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_fd.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.TateLimit

theorem UpperTheory.V.K.tensSurj :
    ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T], AddMonoid.IsTorsion T → Function.Surjective (fun t : T => ((1 : ℤ_[l]) ⊗ₜ[ℤ] t : ℤ_[l] ⊗[ℤ] T)) := by sorry
