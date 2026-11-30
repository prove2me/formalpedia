-- Prove2me | Theorems.hex_7f.hex_b8.Thm_GlobalTheory_RootFibre_toFrac_injective
-- name    : GlobalTheory.RootFibre.toFrac_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:11.722529+00:00
-- url     : https://prove2.me/theorems/7fb85322-5088-5d6f-a854-9d799ad69fdf
-- title:
--   Root Fibre: to Frac injective
-- statement:
--   The Root Fibre construction uses the to Frac injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedOfFormallyEtale.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedOfFormallyEtale.lean#L22-L33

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

theorem GlobalTheory.RootFibre.toFrac_injective [Module.Flat R L] : Function.Injective (toFrac R L Q) := by sorry
