-- Prove2me | Theorems.hex_5b.hex_96.Thm_Formalism_MainNotions_SumRepresentations_diagHom_coe
-- name    : Formalism.MainNotions.SumRepresentations.diagHom_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:39:34.10718+00:00
-- url     : https://prove2.me/theorems/5b969453-c0b6-597b-bb50-b80ad1dc006c
-- title:
--   Sum Representations: diag Hom coe
-- statement:
--   The Sum Representations construction uses the diag Hom coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1317-L1324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1317-L1324

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}

theorem Formalism.MainNotions.SumRepresentations.diagHom_coe (r n : ℕ) (u : kˣ) :
    ((diagHom k r n u : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) =
      Matrix.diagonal (fun j : Fin n => if (j : ℕ) < r then 1 else (u : k)) := by sorry
