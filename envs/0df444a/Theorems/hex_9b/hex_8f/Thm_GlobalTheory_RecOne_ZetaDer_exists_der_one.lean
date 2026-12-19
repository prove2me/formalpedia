-- Prove2me | Theorems.hex_9b.hex_8f.Thm_GlobalTheory_RecOne_ZetaDer_exists_der_one
-- name    : GlobalTheory.RecOne.ZetaDer.exists_der_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:20:06.480063+00:00
-- url     : https://prove2.me/theorems/9b8f53b3-3d45-5e88-9293-5318b515dc3f
-- title:
--   Zeta Der: exists der one
-- statement:
--   The Zeta Der construction uses the exists der one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsZetaDerivationInertiaCyclotomicAlgebra.lean#L17-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsZetaDerivationInertiaCyclotomicAlgebra.lean#L17-L50

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_0d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionZetaDerivationModIntegralClosure
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicDvdOfAevalPrimitiveRootInertiaFixedStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsZetaDerivationInertiaCyclotomicAlgebra
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
noncomputable section
open GlobalTheory GlobalTheory.RecOne GlobalTheory.RecOne.ZetaDer
open Polynomial
variable {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]

theorem GlobalTheory.RecOne.ZetaDer.exists_der_one (z : S) (μ : M)
    (hwd : ∀ Q : R[X], aeval z Q = 0 → aeval z (derivative Q) • μ = 0) :
    ∃ D : S → M, IsDerOn (Algebra.adjoin R {z}) D ∧ D z = μ := by sorry
