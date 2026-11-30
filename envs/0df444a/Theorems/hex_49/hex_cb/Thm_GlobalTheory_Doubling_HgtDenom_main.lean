-- Prove2me | Theorems.hex_49.hex_cb.Thm_GlobalTheory_Doubling_HgtDenom_main
-- name    : GlobalTheory.Doubling.HgtDenom.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:10:10.568921+00:00
-- url     : https://prove2.me/theorems/49cb3005-e7fe-5adc-b5e0-11ef4a150a7d
-- title:
--   Hgt Denom: main
-- statement:
--   The Hgt Denom construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionLocal.lean#L101-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionLocal.lean#L101-L132

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_2a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Doubling GlobalTheory.Doubling.HgtDenom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Doubling.HgtDenom.main : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 →
    ∀ (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (hQ : Q = dblGram finSumFinEquiv J) (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L]
      (v : HeightOneSpectrum (𝓞 F)), HasIwasawa σ Q (KFin σ Q L v) → ∀ g : GLoc σ J v,
      ∃ c : Fv F v, c ≠ 0 ∧ ‖c‖₊ ≤ 1 ∧ hgtFin σ Q L v (ioH (Fv F v) σ hQ (g, 1)) = ‖c‖₊ ∧
        ∀ m : ℕ, ‖(m : Fv F v)‖₊ ≤ ‖c‖₊ → ∀ y ∈ latLoc F L v,
          m • ((matHom (Fv F v) σ J g).1 *ᵥ y) ∈ latLoc F L v ∧ m • ((matHom (Fv F v) σ J g⁻¹).1 *ᵥ y) ∈ latLoc F L v := by sorry
