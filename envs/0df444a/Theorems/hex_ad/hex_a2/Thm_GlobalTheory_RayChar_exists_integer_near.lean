-- Prove2me | Theorems.hex_ad.hex_a2.Thm_GlobalTheory_RayChar_exists_integer_near
-- name    : GlobalTheory.RayChar.exists_integer_near
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:29.550999+00:00
-- url     : https://prove2.me/theorems/ada28bf2-5070-58e3-bccb-073292f3f128
-- title:
--   Ray Char: exists integer near
-- statement:
--   The Ray Char construction uses the exists integer near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsIdealsPrimeToEqSpan.lean#L355-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsIdealsPrimeToEqSpan.lean#L355-L378

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayChar
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.Mem.UnitIndex GlobalTheory.Idele WithZero
variable {E : Type} [Field E] [NumberField E]
variable {A : Type} [CommGroup A]
variable {𝔪 : Ideal (𝓞 E)} {f : idealsPrimeTo 𝔪 →* A} {ψ : Ideles E →* A}

theorem GlobalTheory.RayChar.exists_integer_near (hm : 𝔪 ≠ ⊥) {v : HeightOneSpectrum (𝓞 E)} {n : ℕ} {𝔫 : Ideal (𝓞 E)}
    (hd : 𝔪 = v.asIdeal ^ n * 𝔫) (hv : ¬ v.asIdeal ∣ 𝔫) {u : (v.adicCompletion E)ˣ} (hu : IsUnitAt v u) :
    ∃ x : 𝓞 E, x ∉ v.asIdeal ∧ x - 1 ∈ 𝔫 ∧ Valued.v (at' v x - u) ≤ exp (-ex 𝔪 v) := by sorry
