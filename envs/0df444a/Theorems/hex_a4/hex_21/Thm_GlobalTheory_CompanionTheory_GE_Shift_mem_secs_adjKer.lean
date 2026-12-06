-- Prove2me | Theorems.hex_a4.hex_21.Thm_GlobalTheory_CompanionTheory_GE_Shift_mem_secs_adjKer
-- name    : GlobalTheory.CompanionTheory.GE.Shift.mem_secs_adjKer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:16:16.31931+00:00
-- url     : https://prove2.me/theorems/a421d697-04e5-5b25-8886-651538fe3ddf
-- title:
--   Shift: mem secs adj Ker
-- statement:
--   The Shift construction uses the mem secs adj Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperPullbackSystemQuasicoherent.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperPullbackSystemQuasicoherent.lean#L38-L44

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardIdealPowerShiftStatement
import Definitions.hex_41.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCoverStatement
import Definitions.hex_cf.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSectionIdealPowerStatement
import Definitions.hex_3f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherentStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_3c.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPullbackSystemQuasicoherent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Shift

theorem GlobalTheory.CompanionTheory.GE.Shift.mem_secs_adjKer {X Z : Scheme.{0}} (φ : Z ⟶ X) {E : X.Modules}
    (B : Subobject ((Scheme.Modules.pullback φ).obj E)) (V : X.Opens) (x : Γ(E, V))
    (hx : (adjMap φ B).app V x = 0) : x ∈ secs (adjKer φ B) V := by sorry
