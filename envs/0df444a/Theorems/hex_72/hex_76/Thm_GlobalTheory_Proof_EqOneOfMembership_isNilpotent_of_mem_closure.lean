-- Prove2me | Theorems.hex_72.hex_76.Thm_GlobalTheory_Proof_EqOneOfMembership_isNilpotent_of_mem_closure
-- name    : GlobalTheory.Proof.EqOneOfMembership.isNilpotent_of_mem_closure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:26.948875+00:00
-- url     : https://prove2.me/theorems/7276de12-f4ea-5a34-86f4-9590145bd104
-- title:
--   Eq One Of Membership: is Nilpotent of mem closure
-- statement:
--   The Eq One Of Membership construction uses the is Nilpotent of mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L76-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOneOfMembership.lean#L76-L115

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EqOneOfMembership
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open scoped TensorProduct

theorem GlobalTheory.Proof.EqOneOfMembership.isNilpotent_of_mem_closure {A : Type} [CommRing A] {k : ℕ} {x : GL (Fin k) A}
    (hx : x ∈ Subgroup.closure (upperUni k A)) :
    IsNilpotent ((x : Matrix (Fin k) (Fin k) A) - 1) := by sorry
