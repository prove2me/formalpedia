-- Prove2me | Theorems.hex_d7.hex_b7.Thm_UpperTheory_V_PropA_dualUnip
-- name    : UpperTheory.V.PropA.dualUnip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:29:49.201145+00:00
-- url     : https://prove2.me/theorems/d7b7cd36-ffde-400b-8d14-3ace44000b10
-- title:
--   Prop A: dual Unip
-- statement:
--   The Prop A construction uses the dual Unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/DualUnip.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/DualUnip.lean#L9-L34

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
import Definitions.hex_ac.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_DualDiv
import Definitions.hex_fe.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_TorsFin
import Definitions.hex_9a.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_DualUnip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA Formalism.GaloisCohomology

theorem UpperTheory.V.PropA.dualUnip :
    ∀ (l : ℕ) [Fact l.Prime] (D : Type) [AddCommGroup D] [Module ℤ_[l] D] (g : Module.End ℤ_[l] D) (t : Module.End ℤ_[l] (D →ₗ[ℤ_[l]] QZ l)),
      Module.Finite ℤ_[l] (D →ₗ[ℤ_[l]] QZ l) → (∀ x φ, t x φ = x (g φ)) → (∀ φ : D, ∃ k : ℕ, ((g - 1) ^ k) φ = 0) → Unip t := by sorry
