-- Prove2me | Theorems.hex_b2.hex_1d.Thm_GlobalTheory_T_levelFrameLift_unitaryAut_near_adelicMatrix_depth_one
-- name    : GlobalTheory.T.levelFrameLift_unitaryAut_near_adelicMatrix_depth_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:25:44.534578+00:00
-- url     : https://prove2.me/theorems/b21d4214-c453-5a78-85f7-e8f2a5d3b735
-- title:
--   T: level Frame Lift unitary Aut near adelic Matrix depth one
-- statement:
--   The T construction uses the level Frame Lift unitary Aut near adelic Matrix depth one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelFrameLiftUnitaryAutNearAdelicMatrixDepthOneStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelFrameLiftUnitaryAutNearAdelicMatrixDepthOneStatement.lean#L12-L13

import Mathlib
import Definitions.hex_7a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelFrameLiftUnitaryAutNearAdelicMatrixDepthOne
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelFrameLiftUnitaryAutNearAdelicMatrixDepthOneStatement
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

theorem GlobalTheory.T.levelFrameLift_unitaryAut_near_adelicMatrix_depth_one : ∀ {D : D7} {X : Fields} (s : Seam D X) {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E n ST SG) (w : SG) (g : UF X.E n), ((qOf w.1 : ℕ) : 𝓞 X.E) ∉ w.1.asIdeal ^ 2 → ∀ (y : GL (Fin n) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)), NearAt (seamP s w.1) 1 y (seamGL s (d.1.liftFr w)) → NearAt (seamP s w.1) 1 (ratA D.host.F (seamGL s g.1) * y) (seamGL s (((g, (1 : GLG X.E n SG)) • d).1.liftFr w)) := by sorry
