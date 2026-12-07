-- Prove2me | Theorems.hex_a0.hex_92.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_zero_mem_boxE
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.zero_mem_boxE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:28:15.252046+00:00
-- url     : https://prove2.me/theorems/a0926756-87f3-5a2a-bf69-bd4cb0ececc4
-- title:
--   Simple: zero mem box E
-- statement:
--   The Simple construction uses the zero mem box E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZeroMemBoxF.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZeroMemBoxF.lean#L23-L24

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RedCov.Simple.zero_mem_boxE {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : AF F ⊗[F] E) ∈ boxE F E ρ := by sorry
