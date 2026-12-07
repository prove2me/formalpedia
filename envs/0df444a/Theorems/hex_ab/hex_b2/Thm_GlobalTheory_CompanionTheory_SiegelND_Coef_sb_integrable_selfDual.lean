-- Prove2me | Theorems.hex_ab.hex_b2.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_sb_integrable_selfDual
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.sb_integrable_selfDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:27:07.193593+00:00
-- url     : https://prove2.me/theorems/abb29fdf-60a5-5261-b441-e795c9b9b8a0
-- title:
--   Coef: sb integrable self Dual
-- statement:
--   The Coef construction uses the sb integrable self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatIntegrableAdelic.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatIntegrableAdelic.lean#L10-L12

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_79.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilOrbitalIntegralFormula
import Definitions.hex_ec.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.sb_integrable_selfDual : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (n : ℕ), 2 * n < M → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ dx : Measure (Fin n → Fin M → AF F ⊗[F] E), SdW F E σ M J (AF F) ψ n dx → ∀ Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ, IsSchwartzBruhat Φ → Integrable Φ dx := by sorry
