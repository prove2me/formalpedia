-- Prove2me | Theorems.hex_8c.hex_72.Thm_GlobalTheory_CompanionTheory_CasimirDS_L_one
-- name    : GlobalTheory.CompanionTheory.CasimirDS.L_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:52:05.993254+00:00
-- url     : https://prove2.me/theorems/8c724cab-6dda-5710-8613-d6b664c10420
-- title:
--   Casimir DS: L one
-- statement:
--   The Casimir DS construction uses the L one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasimirDiagonalSum.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasimirDiagonalSum.lean#L75-L77

import Mathlib
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumDeterminantEigenvalue
import Definitions.hex_43.hex_3e.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_CasimirScalarOfCapelliDeterminantEigenvalueImpor
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_12.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CasimirDS
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}

theorem GlobalTheory.CompanionTheory.CasimirDS.L_one (U : URep k r) (Y : Mx k r) (x : M (one U)) (c : Unit) : L (one U) Y x c = U.dC Y (x c) := by sorry
