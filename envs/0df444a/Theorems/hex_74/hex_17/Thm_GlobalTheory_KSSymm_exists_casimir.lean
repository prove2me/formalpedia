-- Prove2me | Theorems.hex_74.hex_17.Thm_GlobalTheory_KSSymm_exists_casimir
-- name    : GlobalTheory.KSSymm.exists_casimir
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:19:43.895153+00:00
-- url     : https://prove2.me/theorems/74172f05-0d07-5eff-a4aa-2f2158f0e9f9
-- title:
--   KSSymm: exists casimir
-- statement:
--   The KSSymm construction uses the exists casimir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCoprime.lean#L113-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCoprime.lean#L113-L147

import Mathlib
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealGeneratedPrimeToL
import Definitions.hex_25.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomIdPow
import Definitions.hex_f7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct GlobalTheory.RealMult
open GlobalTheory GlobalTheory.KSSymm

theorem GlobalTheory.KSSymm.exists_casimir (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] :
    ∃ (n : ℕ) (e t : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → R ⊗[ℤ] 𝓞 F) (τ : R ⊗[ℤ] 𝓞 F →ₗ[R] R), n.Coprime l ∧
      (∀ (f : R ⊗[ℤ] 𝓞 F →ₗ[R] R) (s : R ⊗[ℤ] 𝓞 F), ∑ i, f (s * e i) • t i = s * ∑ i, f (e i) • t i) ∧
      ∑ i, τ (t i) • e i = n := by sorry
