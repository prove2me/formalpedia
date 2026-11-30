-- Prove2me | Theorems.hex_a1.hex_44.Thm_Formalism_LFunctionChainParameters_LHost_exists_frob_odd
-- name    : Formalism.LFunctionChainParameters.LHost.exists_frob_odd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T01:49:46.351952+00:00
-- url     : https://prove2.me/theorems/a1443457-8ca6-5d88-bdbc-fd8738e34713
-- title:
--   LHost: exists frob odd
-- statement:
--   The LHost construction uses the exists frob odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/GaloisMapComplexConjugation.lean#L853-L908
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/GaloisMapComplexConjugation.lean#L853-L908

import Definitions.hex_4b.hex_9e.Def_Formalism_SizeWindowBrackets_GaloisToProductIsIso
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
import Definitions.hex_a3.hex_6d.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_FrobMulInertia
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Theorems.hex_ba.hex_84.Thm_Formalism_FrobeniusOrbits_hostDecomp
import Theorems.hex_eb.hex_df.Thm_Formalism_FrobeniusOrbits_hostFrob_of
import Theorems.hex_45.hex_ba.Thm_Formalism_FrobeniusOrbits_hostGalSpec
import Theorems.hex_52.hex_d1.Thm_Formalism_FrobeniusOrbits_hostGalois
import Theorems.hex_6b.hex_d1.Thm_Formalism_FrobeniusOrbits_hostInertia
import Theorems.hex_ba.hex_ef.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerGalois
import Theorems.hex_e3.hex_1c.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_card_under
import Theorems.hex_93.hex_96.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_cyc_frob
import Theorems.hex_88.hex_4c.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_frob_sgn
import Theorems.hex_02.hex_04.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_intCast_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData
open Formalism.FrobeniusOrbits (HostHyp HGrp hcl)
open NumberField Ideal
open Formalism.FrobeniusOrbits (hostE galE aE bE hostGalois hostGalSpec hostInertia hostDecomp hostFrob_of)
open Formalism.TwoAdicCyclotomicDecomposition (IsLayer galMap layerGalois odd_cyc_frob odd_frob_sgn odd_card_under odd_intCast_mem_iff)
variable {e q d : ℕ} {L : Type} [Field L] [NumberField L] {ζ a b : L}
variable [Fact q.Prime] [Fact d.Prime]
omit [Fact q.Prime] [Fact d.Prime]

theorem Formalism.LFunctionChainParameters.LHost.exists_frob_odd (h : HostHyp q d) (hL : IsLayer (e + 2) q d ζ a b) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (P : Ideal (𝓞 (hostE ζ a b))) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] :
    ∃ σ₀ : hostE ζ a b ≃ₐ[ℚ] hostE ζ a b, IsArithFrobAt ℤ σ₀ P ∧
      (∀ hp : p.Coprime (2 ^ (e + 2)), (galE e ζ a b σ₀).2 = hcl e (ZMod.unitOfCoprime p hp)) ∧
      (p ≠ q → (((galE e ζ a b σ₀).1.1 : ℤˣ) : ℤ) = jacobiSym (-(q : ℤ)) p) ∧
      (p ≠ d → (((galE e ζ a b σ₀).1.2 : ℤˣ) : ℤ) = jacobiSym (-(d : ℤ)) p) := by sorry
