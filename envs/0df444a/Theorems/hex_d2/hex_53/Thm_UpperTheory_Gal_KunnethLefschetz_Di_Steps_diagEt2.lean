-- Prove2me | Theorems.hex_d2.hex_53.Thm_UpperTheory_Gal_KunnethLefschetz_Di_Steps_diagEt2
-- name    : UpperTheory.Gal.KunnethLefschetz.Di.Steps.diagEt2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:18:32.636493+00:00
-- url     : https://prove2.me/theorems/d2538c39-766e-5ac3-808b-cbae46ddc188
-- title:
--   Steps: diag Et2
-- statement:
--   The Steps construction uses the diag Et2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/UntwZero.lean#L102-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/UntwZero.lean#L102-L136

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_UntwZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
set_option maxHeartbeats 1000000

theorem UpperTheory.Gal.KunnethLefschetz.Di.Steps.diagEt2 (H : Steps) (hI : In) (hQ : QDiag) : DiagEt2 := by sorry
