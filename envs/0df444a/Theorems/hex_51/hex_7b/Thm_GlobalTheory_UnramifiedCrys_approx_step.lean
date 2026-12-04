-- Prove2me | Theorems.hex_51.hex_7b.Thm_GlobalTheory_UnramifiedCrys_approx_step
-- name    : GlobalTheory.UnramifiedCrys.approx_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:05:12.843097+00:00
-- url     : https://prove2.me/theorems/517b7cc9-9197-580b-a580-b6d0376e3f1f
-- title:
--   Unramified Crys: approx step
-- statement:
--   The Unramified Crys construction uses the approx step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSubLtOneOfFix.lean#L163-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSubLtOneOfFix.lean#L163-L226

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.UnramifiedCrys
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {R : Type} [CommRing R] [IsDomain R] [CharP R p]
  [PerfectRing R p] (ρ : G →* (R ≃+* R))

theorem GlobalTheory.UnramifiedCrys.approx_step
    (hopen : ∀ (y : R) (m : ℕ), 0 < m → y ^ p ^ m = y → ∀ᶠ g in 𝓝 (1 : G), ρ g y = y)
    (c : G → ℤ_[p]) (hc : Continuous c) (hadd : ∀ g h, c (g * h) = c g + c h)
    (hJ : ∀ g, (∀ m, 0 < m → g ∈ fixer ρ p m) → c g = 0) (n : ℕ) (b : WittVector p R)
    (hb : ∀ᶠ g in 𝓝ˢ {g : G | ∀ m, 0 < m → g ∈ fixer ρ p m}, WittVector.map (ρ g).toRingHom b = b)
    (hd : ∀ g, (p : WittVector p R) ^ n ∣ WittVector.map (ρ g).toRingHom b - b - zlW p R (c g)) :
    ∃ b' : WittVector p R, (p : WittVector p R) ^ n ∣ b - b' ∧
      (∀ᶠ g in 𝓝ˢ {g : G | ∀ m, 0 < m → g ∈ fixer ρ p m},
        WittVector.map (ρ g).toRingHom b' = b') ∧
      ∀ g, (p : WittVector p R) ^ (n + 1) ∣
        WittVector.map (ρ g).toRingHom b' - b' - zlW p R (c g) := by sorry
