-- Prove2me | Theorems.hex_97.hex_5d.Thm_GlobalTheory_Mem_Col2_LevRead_exists_prime
-- name    : GlobalTheory.Mem.Col2.LevRead.exists_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:40:09.579356+00:00
-- url     : https://prove2.me/theorems/975d3e5a-a479-5b6b-ba9f-4efad783555b
-- title:
--   Lev Read: exists prime
-- statement:
--   The Lev Read construction uses the exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueEqZeroIff.lean#L242-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueEqZeroIff.lean#L242-L257

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 F)} (φ : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
  (hφ : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = a)
include hφ

theorem GlobalTheory.Mem.Col2.LevRead.exists_prime : ∃ (w : HeightOneSpectrum (𝓞 E)) (ρ : 𝓞 E ⧸ w.asIdeal →+* Formalism.L2.Forms.kv F v), w.under (𝓞 F) = v ∧
    (∀ r : 𝓞 E, r ∈ w.asIdeal ↔ Valued.v (φ (inclE (F := F) (v.adicCompletion F) (r : E))) < 1) ∧
    ∀ (z : AfE F E) (c : 𝓞 E ⧸ w.asIdeal), HasRes w (adAt F w z) c →
      ∃ h : φ (prV (E := E) v z) ∈ v.adicCompletionIntegers F, IsLocalRing.residue (v.adicCompletionIntegers F) ⟨_, h⟩ = ρ c := by sorry
