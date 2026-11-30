-- Prove2me | Theorems.hex_4a.hex_a5.Thm_Formalism_MainNotions_LocalModelPeriodLattices_conj_emb
-- name    : Formalism.MainNotions.LocalModelPeriodLattices.conj_emb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:01:11.177613+00:00
-- url     : https://prove2.me/theorems/4aa59259-001a-4b36-8603-b4b7c9c8866e
-- title:
--   Local Model Period Lattices: conj emb
-- statement:
--   The Local Model Period Lattices construction uses the conj emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L155-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L155-L161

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
open NumberField NumberField.IsCMField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum
open scoped BigOperators nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.LocalModelPeriodLattices.conj_emb (D : Formalism.BasicNotions.D7) (g : D.R.GG) :
    ComplexEmbedding.conjugate (D.host.emb g) = D.host.emb (D.R.cc * g) := by sorry
