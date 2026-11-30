-- Prove2me | Theorems.hex_ca.hex_6f.Thm_Formalism_L2_G_Model_beta_dualB
-- name    : Formalism.L2.G.Model.beta_dualB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:14:10.691052+00:00
-- url     : https://prove2.me/theorems/ca6fcad6-1cfd-50bd-8c21-5532ff77b66d
-- title:
--   Model: beta dual B
-- statement:
--   The Model construction uses the beta dual B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideTen.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideTen.lean#L77-L82

import Definitions.hex_85.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideDef
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {Kf : Type} [Field Kf]

theorem Formalism.L2.G.Model.beta_dualB {V : Type} [AddCommGroup V] [Module Kf V] {I : Type} [Fintype I] [DecidableEq I]
    (β : V ≃ₗ[Kf] Module.Dual Kf V) (Z : Module.Basis I Kf V) (j : I) : β (dualB β Z j) = Z.coord j := by sorry
