-- Prove2me | Theorems.hex_91.hex_2e.Thm_GlobalTheory_ShFam_DatOf_smul_form_cast
-- name    : GlobalTheory.ShFam.DatOf.smul_form_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T07:10:48.68579+00:00
-- url     : https://prove2.me/theorems/912e657b-3709-5c91-b54e-42dc1fefdd59
-- title:
--   Dat Of: smul form cast
-- statement:
--   The Dat Of construction uses the smul form cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmulMemBase.lean#L571-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmulMemBase.lean#L571-L578

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.DatOf
open NumberField Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Pj.DatLin
open scoped TensorProduct Pointwise nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local semireducible] coord

theorem GlobalTheory.ShFam.DatOf.smul_form_cast (D : D7) (S : HSpace D.host.E) (hI : FormInt D S) (ε : ℤ) (x y : lat D S) :
    (((ε • intForm (formQ D S) hI) x y : ℤ) : ℚ) =
      (ε : ℚ) * Algebra.trace ℚ D.host.E (D.host.xi0 * S.hT (x : S.V) (y : S.V)) := by sorry
