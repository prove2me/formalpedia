-- Prove2me | Theorems.hex_bf.hex_b4.Thm_UpperTheory_exists_lift_free_to_kernel_of_shortExact_vanishing_sections
-- name    : UpperTheory.exists_lift_free_to_kernel_of_shortExact_vanishing_sections
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:24.983728+00:00
-- url     : https://prove2.me/theorems/bfb4c1bc-1bde-5af1-ac7a-1ea8562c933c
-- title:
--   Upper Theory: exists lift free to kernel of short Exact vanishing sections
-- statement:
--   The Upper Theory construction uses the exists lift free to kernel of short Exact vanishing sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsLiftFreeToKernelOfShortExactVanishingSecti.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsLiftFreeToKernelOfShortExactVanishingSecti.lean#L8-L16

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_45.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequenceStatement
import Definitions.hex_ed.hex_61.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveClHypercohomologySingletonZero
import Definitions.hex_b4.hex_ff.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HypercohomologyPostClEqClComp
import Definitions.hex_d6.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonHypercohomologyFreeOfSuppOfSectionsV
import Definitions.hex_36.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLiftFreeToKernelOfShortExactVanishingSecti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.exists_lift_free_to_kernel_of_shortExact_vanishing_sections :
    ∀ (Q : Scheme.{0} → Prop) (S : ShortComplex (Shv ℤ)), S.ShortExact → (∀ U : Scheme.{0}, Q U → Subsingleton (Sec S.X₃ U)) → ∀ P : PSh, Supp Q P → ∀ f : (free ℤ).obj P ⟶ S.X₂, ∃ h : (free ℤ).obj P ⟶ S.X₁, h ≫ S.f = f := by sorry
