-- Prove2me | Theorems.hex_58.hex_f5.Thm_GlobalTheory_RootFibre_finite_integralClosure
-- name    : GlobalTheory.RootFibre.finite_integralClosure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:12:20.724334+00:00
-- url     : https://prove2.me/theorems/58f5a6d1-d28f-4e79-907f-07d97bbf9147
-- title:
--   Root Fibre: finite integral Closure
-- statement:
--   The Root Fibre construction uses the finite integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedOfFormallyEtale.lean#L35-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedOfFormallyEtale.lean#L35-L70

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedOfFormallyEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.RootFibre
variable (R L Q : Type) [CommRing R] [CommRing L] [Algebra R L] [CommRing Q] [Algebra R Q] [IsDomain Q]

theorem GlobalTheory.RootFibre.finite_integralClosure [Module.Flat R L] [Algebra.FormallyEtale R L] [Algebra.EssFiniteType R L]
    [IsIntegrallyClosed Q] [IsNoetherianRing Q] :
    Module.Finite Q (integralClosure Q (Q ⊗[R] L)) := by sorry
