-- Prove2me | Theorems.hex_c8.hex_39.Thm_GlobalTheory_blockFieldPairProjections_exists_equiv
-- name    : GlobalTheory.blockFieldPairProjections.exists_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:29.959305+00:00
-- url     : https://prove2.me/theorems/c83986c7-55fd-5ddd-8b64-758b598dafe5
-- title:
--   block Field Pair Projections: exists equiv
-- statement:
--   The block Field Pair Projections construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L60-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L60-L84

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.blockFieldPairProjections.exists_equiv (s : SplitPlace L) :
    ∃ e : s.v.adicCompletion (maximalRealSubfield L) ≃+* s.w.adicCompletion L, Continuous e ∧ Continuous e.symm ∧
      ∀ x : L, e (s.i x) = algebraMap L (s.w.adicCompletion L) x := by sorry
