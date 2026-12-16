-- Prove2me | Theorems.hex_a4.hex_d3.Thm_GlobalTheory_T_transportedLattice_of_linearAutImage_eq_matrixImage
-- name    : GlobalTheory.T.transportedLattice_of_linearAutImage_eq_matrixImage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:52:21.207099+00:00
-- url     : https://prove2.me/theorems/a4d36e1e-c161-55be-8bef-386ca1ebe7aa
-- title:
--   T: transported Lattice of linear Aut Image eq matrix Image
-- statement:
--   The T construction uses the transported Lattice of linear Aut Image eq matrix Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedLatticeOfLinearAutImageEqMatrixImageStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedLatticeOfLinearAutImageEqMatrixImageStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticeOfLinearAutImageEqMatrixImage
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_cc.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticeOfLinearAutImageEqMatrixImageStatement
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

theorem GlobalTheory.T.transportedLattice_of_linearAutImage_eq_matrixImage : ∀ {D : D7} {X : Fields} (s : Seam D X) {n : ℕ} (g : Sp X.E n ≃ₗ[X.E] Sp X.E n) (N : Submodule (𝓞 X.E) (Sp X.E n)), s.lat (Formalism.HermitianLatticesTheory.gmap g N) = Formalism.MainNotions.G.KAat.mvL (seamGL s g) (s.lat N) := by sorry
