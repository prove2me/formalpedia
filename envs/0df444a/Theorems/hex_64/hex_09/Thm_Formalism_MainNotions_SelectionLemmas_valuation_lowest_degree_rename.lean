-- Prove2me | Theorems.hex_64.hex_09.Thm_Formalism_MainNotions_SelectionLemmas_valuation_lowest_degree_rename
-- name    : Formalism.MainNotions.SelectionLemmas.valuation_lowest_degree_rename
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:35:51.480157+00:00
-- url     : https://prove2.me/theorems/6409cc16-f80c-4c31-bf13-367070903de0
-- title:
--   Selection Lemmas: valuation lowest degree rename
-- statement:
--   The Selection Lemmas construction uses the valuation lowest degree rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeRename.lean#L236-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeRename.lean#L236-L246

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

theorem Formalism.MainNotions.SelectionLemmas.valuation_lowest_degree_rename (R : Type) [CommRing R] (ι κ : Type) (f : ι → κ) (n : ℕ) [NeZero n] (LL : Letters κ) (S : Set κ)
      (A : MvPolynomial (ι × Fin n) R) (hf : Function.Injective f) :
    valS LL S (rename (fun v : ι × Fin n => (f v.1, v.2)) A) =
        valS (⟨fun i => LL.vec (f i)⟩ : Letters ι) (f ⁻¹' S) A ∧
      lam1S LL S (rename (fun v : ι × Fin n => (f v.1, v.2)) A) =
        lam1S (⟨fun i => LL.vec (f i)⟩ : Letters ι) (f ⁻¹' S) A := by sorry
