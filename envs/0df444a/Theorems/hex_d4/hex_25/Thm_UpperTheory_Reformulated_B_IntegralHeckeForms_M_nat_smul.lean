-- Prove2me | Theorems.hex_d4.hex_25.Thm_UpperTheory_Reformulated_B_IntegralHeckeForms_M_nat_smul
-- name    : UpperTheory.Reformulated.B.IntegralHeckeForms.M_nat_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:28:31.734902+00:00
-- url     : https://prove2.me/theorems/d425aea7-95e6-56b4-89dd-d33511884ebe
-- title:
--   Integral Hecke Forms: M nat smul
-- statement:
--   The Integral Hecke Forms construction uses the M nat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralHeckeForms.lean#L12-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralHeckeForms.lean#L12-L34

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_94.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralHeckeForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Submodule.module._proof_1 Formalism.MainNotions.S.lf._proof_1 Formalism.MainNotions.S.starE

theorem UpperTheory.Reformulated.B.IntegralHeckeForms.M_nat_smul :
    ∀ (D : Formalism.BasicNotions.D7) {T : D.host.E}
    (F0 : Formalism.MainNotions.S.FlagG (Formalism.MainNotions.S.VS D) D.R.rS T)
    (M : Submodule (NumberField.RingOfIntegers D.host.E) (Formalism.MainNotions.S.WbQ D F0)),
    Submodule.span D.host.E (↑M : Set (Formalism.MainNotions.S.WbQ D F0)) = ⊤ →
      ∀ (m : Formalism.MainNotions.S.WbQ D F0),
        ∃ (k : ℕ),
          k ≠ (0 : ℕ) ∧
            (↑k : NumberField.RingOfIntegers D.host.E) • m ∈
              M := by sorry
