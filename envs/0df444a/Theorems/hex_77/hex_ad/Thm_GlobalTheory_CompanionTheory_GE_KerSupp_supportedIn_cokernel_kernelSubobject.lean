-- Prove2me | Theorems.hex_77.hex_ad.Thm_GlobalTheory_CompanionTheory_GE_KerSupp_supportedIn_cokernel_kernelSubobject
-- name    : GlobalTheory.CompanionTheory.GE.KerSupp.supportedIn_cokernel_kernelSubobject
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T21:00:28.117132+00:00
-- url     : https://prove2.me/theorems/77ad357a-a212-5e74-b3bc-9f5880f38ef6
-- title:
--   Ker Supp: supported In cokernel kernel Subobject
-- statement:
--   The Ker Supp construction uses the supported In cokernel kernel Subobject property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardClosedSystemAuxiliary.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PushforwardClosedSystemAuxiliary.lean#L11-L23

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardClosedSystemAuxiliary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.KerSupp

theorem GlobalTheory.CompanionTheory.GE.KerSupp.supportedIn_cokernel_kernelSubobject {X : Scheme.{0}} {F G : X.Modules} (g : F ⟶ G) {T : Set X}
    (h : Scheme.Modules.SupportedIn G T) :
    Scheme.Modules.SupportedIn (cokernel (kernelSubobject g).arrow) T := by sorry
