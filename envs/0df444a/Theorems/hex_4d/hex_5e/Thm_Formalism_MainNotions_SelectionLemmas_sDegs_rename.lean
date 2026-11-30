-- Prove2me | Theorems.hex_4d.hex_5e.Thm_Formalism_MainNotions_SelectionLemmas_sDegs_rename
-- name    : Formalism.MainNotions.SelectionLemmas.sDegs_rename
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:51:04.816799+00:00
-- url     : https://prove2.me/theorems/4d5e411c-1628-4fee-8be1-ad5977954a1d
-- title:
--   Selection Lemmas: s Degs rename
-- statement:
--   The Selection Lemmas construction uses the s Degs rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeRename.lean#L220-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeRename.lean#L220-L234

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_bf.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_SegRing
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas
open Formalism.MainNotions.G

theorem Formalism.MainNotions.SelectionLemmas.sDegs_rename {R : Type} [CommRing R] {ι κ : Type} (f : ι → κ) (hf : Function.Injective f) {n : ℕ}
    (LL : Letters κ) (S : Set κ) (j : Fin n) (A : MvPolynomial (ι × Fin n) R) :
    sDegs LL S j (rename (fun v : ι × Fin n => (f v.1, v.2)) A) =
      sDegs (⟨fun i => LL.vec (f i)⟩ : Letters ι) (f ⁻¹' S) j A := by sorry
