-- Prove2me | Theorems.hex_bb.hex_e3.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Q_qp
-- name    : GlobalTheory.CompanionTheory.BmuAdapt.Q_qp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T07:32:15.735805+00:00
-- url     : https://prove2.me/theorems/bbe38201-1dd2-447d-bb57-f9ad6b52a04f
-- title:
--   Bmu Adapt: Q qp
-- statement:
--   The Bmu Adapt construction uses the Q qp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AdaptExists.lean#L205-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/AdaptExists.lean#L205-L206

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_6e.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuAdapt
variable {k r : ℕ} {i j : Fin (2 * r + k + 1)}

theorem GlobalTheory.CompanionTheory.BmuAdapt.Q_qp (hi : i.val = r + k) (hj : j.val = r) : Hq k r i j = 1 := by sorry
