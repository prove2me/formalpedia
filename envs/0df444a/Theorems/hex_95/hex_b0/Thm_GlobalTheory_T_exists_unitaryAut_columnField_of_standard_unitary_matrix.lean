-- Prove2me | Theorems.hex_95.hex_b0.Thm_GlobalTheory_T_exists_unitaryAut_columnField_of_standard_unitary_matrix
-- name    : GlobalTheory.T.exists_unitaryAut_columnField_of_standard_unitary_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:35:41.55517+00:00
-- url     : https://prove2.me/theorems/95b01315-f561-5fff-83ac-141e56560bd6
-- title:
--   T: exists unitary Aut column Field of standard unitary matrix
-- statement:
--   The T construction uses the exists unitary Aut column Field of standard unitary matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUnitaryAutColumnFieldOfStandardUnitaryMatrStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUnitaryAutColumnFieldOfStandardUnitaryMatrStatement.lean#L12-L13

import Mathlib
import Definitions.hex_fe.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryAutColumnFieldOfStandardUnitaryMatr
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryAutColumnFieldOfStandardUnitaryMatrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unitaryAut_columnField_of_standard_unitary_matrix : ∀ {D : D7} {X : Fields} (s : Seam D X), s.Ok → ∀ {n : ℕ} (G : GL (Fin n) D.host.E), cT (Formalism.L2.Forms.sigD D : D.host.E →+* D.host.E) (G : Matrix (Fin n) (Fin n) D.host.E) * (G : Matrix (Fin n) (Fin n) D.host.E) = 1 → ∃ g : UF X.E n, seamGL s g.1 = G := by sorry
