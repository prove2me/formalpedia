-- Prove2me | Theorems.hex_93.hex_bc.Thm_GlobalTheory_RegAlgPurityModel_isCohomological_rank_one
-- name    : GlobalTheory.RegAlgPurityModel.isCohomological_rank_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:25:30.804823+00:00
-- url     : https://prove2.me/theorems/93bca7be-c5d0-5589-b130-0cb9092d9bd2
-- title:
--   Reg Alg Purity Model: is Cohomological rank one
-- statement:
--   The Reg Alg Purity Model construction uses the is Cohomological rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsCohomologicalRankOne.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsCohomologicalRankOne.lean#L136-L139

import Mathlib
import Definitions.hex_af.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__RegularAlgebraicPurity_b7c1bd28837ca047
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegAlgPurityModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.RegAlgPurityModel.isCohomological_rank_one (π : CuspSub E 1) (h : (CG.mk π).IsRegAlg) : IsCohomological π := by sorry
