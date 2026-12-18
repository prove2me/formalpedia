-- Prove2me | Theorems.hex_80.hex_f4.Thm_GlobalTheory_Ord2_DivChain_finite_fiber
-- name    : GlobalTheory.Ord2.DivChain.finite_fiber
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:14:34.9975+00:00
-- url     : https://prove2.me/theorems/80f4f18a-88e0-5f6d-a65c-e6a4d174fc43
-- title:
--   Div Chain: finite fiber
-- statement:
--   The Div Chain construction uses the finite fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDivisibleChainPrimaryTorsionGroup.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDivisibleChainPrimaryTorsionGroup.lean#L18-L25

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_b2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDivisibleChainPrimaryTorsionGroup
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.DivChain
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.Ord2.DivChain.finite_fiber {l : ℕ} (hfin : Finite {x : X // l • x = 0}) (y z0 : X) (hz0 : l • z0 = y) :
    Finite {z : X // l • z = y} := by sorry
