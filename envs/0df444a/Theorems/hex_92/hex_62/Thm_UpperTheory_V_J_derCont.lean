-- Prove2me | Theorems.hex_92.hex_62.Thm_UpperTheory_V_J_derCont
-- name    : UpperTheory.V.J.derCont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:09:24.165161+00:00
-- url     : https://prove2.me/theorems/92626b39-5371-5d30-af8f-505ed0b3af30
-- title:
--   J: der Cont
-- statement:
--   The J construction uses the der Cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/ScalarIrreducibility/DerCont.lean#L137-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/ScalarIrreducibility/DerCont.lean#L137-L144

import Definitions.hex_c5.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_RedDefs
import Definitions.hex_20.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_NormLeOneOfInt
import Definitions.hex_ae.hex_0f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSpanModSq
import Definitions.hex_2b.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_DerCont
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr UpperTheory.V.Alg UpperTheory.V.J

theorem UpperTheory.V.J.derCont :
    ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) [Fr.IsCoef l c.O] (R : Type) [CommRing R] [Algebra c.O R] [IsCO c.O R] (y : R →ₐ[c.O] Qbar l),
        ∀ D ∈ PtDer y (Qbar l), ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ a ∈ maximalIdeal R ^ k, ‖D a‖ ≤ ε ∧ ‖y a‖ ≤ ε := by sorry
