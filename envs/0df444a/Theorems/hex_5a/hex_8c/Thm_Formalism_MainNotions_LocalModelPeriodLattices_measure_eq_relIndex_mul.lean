-- Prove2me | Theorems.hex_5a.hex_8c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_measure_eq_relIndex_mul
-- name    : Formalism.MainNotions.LocalModelPeriodLattices.measure_eq_relIndex_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:51:07.954051+00:00
-- url     : https://prove2.me/theorems/5a8cc628-886b-40e2-ab1e-f0fe4865ac13
-- title:
--   Local Model Period Lattices: measure eq rel Index mul
-- statement:
--   The Local Model Period Lattices construction uses the measure eq rel Index mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L992-L1043
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L992-L1043

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
open Topology MeasureTheory
variable {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [MeasurableSpace E] [BorelSpace E]

theorem Formalism.MainNotions.LocalModelPeriodLattices.measure_eq_relIndex_mul (mu : Measure E) [mu.IsAddLeftInvariant] (H A : AddSubgroup E) (hHA : H ≤ A)
    (hH : IsOpen (H : Set E)) (hA : IsCompact (A : Set E)) :
    H.relIndex A ≠ 0 ∧ mu (A : Set E) = (H.relIndex A : ENNReal) * mu (H : Set E) := by sorry
