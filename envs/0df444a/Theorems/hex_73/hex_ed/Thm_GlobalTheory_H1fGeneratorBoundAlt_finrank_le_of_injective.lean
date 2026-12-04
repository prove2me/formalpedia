-- Prove2me | Theorems.hex_73.hex_ed.Thm_GlobalTheory_H1fGeneratorBoundAlt_finrank_le_of_injective
-- name    : GlobalTheory.H1fGeneratorBoundAlt.finrank_le_of_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:35:41.992199+00:00
-- url     : https://prove2.me/theorems/73ed7b65-c22c-57b0-8180-46eaebbf29fd
-- title:
--   H1f Generator Bound Alt: finrank le of injective
-- statement:
--   The H1f Generator Bound Alt construction uses the finrank le of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryMemBlochKatoCocycles.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryMemBlochKatoCocycles.lean#L84-L91

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_25.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlochKatoGeneratorBound
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_H1fGeneratorsBis
import Definitions.hex_8c.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTer
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorBoundAlt
open Module
variable {O : Type} [CommRing O]

theorem GlobalTheory.H1fGeneratorBoundAlt.finrank_le_of_injective {LL : Type} [Field LL] [Algebra O LL] [IsDomain O]
    [IsFractionRing O LL] {N W : Type} [AddCommGroup N] [Module O N] [Module.Free O N]
    [Module.Finite O N] [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W]
    [FiniteDimensional LL W] (f : N →ₗ[O] W) (hf : Function.Injective f) :
    finrank O N ≤ finrank LL W := by sorry
