-- Prove2me | Theorems.hex_49.hex_35.Thm_Formalism_MainNotions_N_JsetEmb_aeval_mem_stable_submodule
-- name    : Formalism.MainNotions.N.JsetEmb.aeval_mem_stable_submodule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:16:16.268451+00:00
-- url     : https://prove2.me/theorems/4935e5db-1126-4165-b484-6d301e2dca3b
-- title:
--   Jset Emb: aeval mem stable submodule
-- statement:
--   The Jset Emb construction uses the aeval mem stable submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L51-L53

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {Qp K LL M : Type*} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
  [AddCommGroup M] [Module LL M]

theorem Formalism.MainNotions.N.JsetEmb.aeval_mem_stable_submodule (T : Module.End LL M) (W : Submodule LL M) (hW : ∀ x ∈ W, T x ∈ W)
    (p : LL[X]) : ∀ x ∈ W, aeval T p x ∈ W := by sorry
