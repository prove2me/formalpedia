-- Prove2me | Theorems.hex_57.hex_b4.Thm_PositivityTheory_Rg_Cz_Coch_intersection_update_fsHerm_neg_one
-- name    : PositivityTheory.Rg.Cz.Coch.intersection_update_fsHerm_neg_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:38:38.41939+00:00
-- url     : https://prove2.me/theorems/57b44cd3-0b5b-5d13-8e38-a951ddfce1d3
-- title:
--   Coch: intersection update fs Herm neg one
-- statement:
--   The Coch construction uses the intersection update fs Herm neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CochainExpansions/EtaExpand.lean#L73-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CochainExpansions/EtaExpand.lean#L73-L98

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_6a.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_SumSumProd
import Definitions.hex_97.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_EtaExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.Coch
open PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] {q N : ℕ}

theorem PositivityTheory.Rg.Cz.Coch.intersection_update_fsHerm_neg_one (τ : E →+* ℂ) (k : Kinf E a) (X : Matrix (Fin a) (Fin a) (Cinf E)) (a' b : Fin a) :
    ∑ x, ∑ y, coord τ ((k.1 * X * star k.1) y x) * kap E a τ k x b * star (kap E a τ k y a') = coord τ (X a' b) := by sorry
