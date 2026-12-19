-- Prove2me | Theorems.hex_a2.hex_00.Thm_GlobalTheory_ConjAut_isPairing_of_isAutCsd
-- name    : GlobalTheory.ConjAut.isPairing_of_isAutCsd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:40:54.553703+00:00
-- url     : https://prove2.me/theorems/a2006c62-fb25-5619-9f53-443cb4eec77b
-- title:
--   Conj Aut: is Pairing of is Aut Csd
-- statement:
--   The Conj Aut construction uses the is Pairing of is Aut Csd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClozelCohomology/ContinuousEntryPairings/IsPairingOfIsAutCsd.lean#L240-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClozelCohomology/ContinuousEntryPairings/IsPairingOfIsAutCsd.lean#L240-L253

import Mathlib
import Definitions.hex_30.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_LocFixed
import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GuDefs
import Definitions.hex_c4.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcPolar
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_62.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SatakeParametersComplexConjugate
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeDualRep
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjOpInvolutive
import Definitions.hex_6f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_IsPairingOfIsAutCsd
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Af.Gu UpperTheory.V.Published GlobalTheory.MonoConj
open scoped Matrix

theorem GlobalTheory.ConjAut.isPairing_of_isAutCsd : GlobalTheory.ConjAut.Tools → ∀ (K Ω : Type) [Field K] [NumberField K] [IsCMField K] [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ), 1 ≤ n →
    ∀ r : G K Ω →* GL (Fin n) (Qbar l), Continuous r → IsAutCsd ι r → ∀ c : G (maximalRealSubfield K) Ω, IsConjEl c →
      ∃ P, IsPairing c r (cycBar K Ω l ^ (1 - (n : ℤ))) P := by sorry
