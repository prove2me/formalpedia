-- Prove2me | Theorems.hex_7b.hex_ff.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_comap_finrank
-- name    : Formalism.MainNotions.N.Ln34.UniversalFiltration.comap_finrank
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:36:48.382272+00:00
-- url     : https://prove2.me/theorems/7bff9475-bf07-5050-8f43-814d067efd1b
-- title:
--   Universal Filtration: comap finrank
-- statement:
--   The Universal Filtration construction uses the comap finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalFiltrationHolds.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalFiltrationHolds.lean#L22-L26

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
open scoped TensorProduct

theorem Formalism.MainNotions.N.Ln34.UniversalFiltration.comap_finrank {LL X : Type*} [Field LL] [AddCommGroup X] [Module LL X] {r : ℕ}
    (Phi : (Fin r → LL) →ₗ[LL] X) (hinj : Function.Injective Phi) (S : Submodule LL X) :
    finrank LL ↥(S.comap Phi) = finrank LL ↥(LinearMap.range Phi ⊓ S) := by sorry
