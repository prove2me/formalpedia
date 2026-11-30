-- Prove2me | Theorems.hex_7a.hex_2d.Thm_GlobalTheory_RayChar_exists_idelic
-- name    : GlobalTheory.RayChar.exists_idelic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:31.993262+00:00
-- url     : https://prove2.me/theorems/7a2df5d7-afa3-52a2-83a1-e192dfa9415c
-- title:
--   Ray Char: exists idelic
-- statement:
--   The Ray Char construction uses the exists idelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsIdealsPrimeToEqSpan.lean#L268-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsIdealsPrimeToEqSpan.lean#L268-L286

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.RayChar.exists_idelic {𝔪 : Ideal (𝓞 E)} (hm : 𝔪 ≠ ⊥) (f : idealsPrimeTo 𝔪 →* A)
    (hf : ∀ (x : 𝓞 E) (J : idealsPrimeTo 𝔪), x - 1 ∈ 𝔪 →
      (J.1 : FractionalIdeal (𝓞 E)⁰ E) = (Ideal.span {x} : Ideal (𝓞 E)) → f J = 1) :
    ∃ ψ : Ideles E →* A, (∀ a : congrIdl 𝔪, ψ a = f (idlPrime 𝔪 a)) ∧ ∀ d ∈ (diagUnits E).range, ψ d = 1 := by sorry
