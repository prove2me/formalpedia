-- Prove2me | Theorems.hex_c1.hex_df.Thm_GlobalTheory_DefU_Wt_isIrreducible_rep
-- name    : GlobalTheory.DefU.Wt.isIrreducible_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:46:31.879838+00:00
-- url     : https://prove2.me/theorems/c1dfe7ee-9a5f-5174-810f-fd7ae9f41a36
-- title:
--   Wt: is Irreducible rep
-- statement:
--   The Wt construction uses the is Irreducible rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightRepresentationIrreducible.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightRepresentationIrreducible.lean#L11-L19

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_24.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDefiniteUnitaryInfinitePointOfUnitaryFamilStatement
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightRepresentationIrreducible
import Theorems.hex_5c.hex_41.Thm_GlobalTheory_DefU_AutSub_isIrreducible_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU

theorem GlobalTheory.DefU.Wt.isIrreducible_rep : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (W : Wt E n),
    W.rep.IsIrreducible := by sorry
