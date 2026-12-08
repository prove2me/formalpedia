-- Prove2me | Theorems.hex_67.hex_e8.Thm_GlobalTheory_ShFam_DatOf_herm_emb
-- name    : GlobalTheory.ShFam.DatOf.herm_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:06:43.334357+00:00
-- url     : https://prove2.me/theorems/67e86582-a1a7-55a0-ab3f-a8ac33ec3841
-- title:
--   Dat Of: herm emb
-- statement:
--   The Dat Of construction uses the herm emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmulMemBase.lean#L352-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmulMemBase.lean#L352-L358

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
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
open ComplexConjugate Matrix
attribute [local instance] Classical.propDecidable

theorem GlobalTheory.ShFam.DatOf.herm_emb (D : D7) (S : HSpace D.host.E) (τ : D.host.E →+* ℂ) (v w : S.V) :
    τ (S.hT v w) = star (fun i => τ (S.frame.repr v i)) ⬝ᵥ
      (gramAt D S τ *ᵥ fun i => τ (S.frame.repr w i)) := by sorry
