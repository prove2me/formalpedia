-- Prove2me | Theorems.hex_d6.hex_4f.Thm_GlobalTheory_NormSum_AdLattice_eq_up_to
-- name    : GlobalTheory.NormSum.AdLattice.eq_up_to
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:59:57.295479+00:00
-- url     : https://prove2.me/theorems/d64fbe4f-c132-5319-abb8-4da54c2f9a04
-- title:
--   Ad Lattice: eq up to
-- statement:
--   The Ad Lattice construction uses the eq up to property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLatticeOfAdelicPoint.lean#L147-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLatticeOfAdelicPoint.lean#L147-L176

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.AdLattice
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.NormSum.AdLattice.eq_up_to (σ : E →ₐ[F] E) (g : GL n 𝒜)
    (hg : g ∈ UPts σ (1 : Matrix n n E) (FiniteAdeleRing (𝓞 F) F)) (p : ℕ)
    (h : ∀ i j, ∃ m : ℕ, Nat.Coprime m p ∧
      (m : 𝒜) * ((g : Matrix n n 𝒜) i j - (1 : Matrix n n 𝒜) i j) ∈ 𝒮) :
    ∃ s : ℕ, Nat.Coprime s p ∧ (∀ x ∈ lat (1 : GL n 𝒜), (s : E) • x ∈ lat g) ∧
      ∀ x ∈ lat g, (s : E) • x ∈ lat (1 : GL n 𝒜) := by sorry
