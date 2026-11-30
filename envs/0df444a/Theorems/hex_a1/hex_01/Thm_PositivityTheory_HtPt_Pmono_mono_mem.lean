-- Prove2me | Theorems.hex_a1.hex_01.Thm_PositivityTheory_HtPt_Pmono_mono_mem
-- name    : PositivityTheory.HtPt.Pmono.mono_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:27:41.670455+00:00
-- url     : https://prove2.me/theorems/a101091c-52ec-5d53-9af5-b4eb08bbe216
-- title:
--   Pmono: mono mem
-- statement:
--   The Pmono construction uses the mono mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ProdDigits.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ProdDigits.lean#L34-L54

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_b7.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSplitIdempotentConjugation
import Definitions.hex_63.hex_73.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiRank
import Definitions.hex_10.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PmonoCount
import Definitions.hex_96.hex_bc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProdDigits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pmono
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem PositivityTheory.HtPt.Pmono.mono_mem (AA : HopfOrder (C := C) R F) (σ : MulChar F R) {p f : ℕ} (hp : p ≠ 0)
    (c : ℕ → R) (hc : ∀ n, c n ∈ xIdeal AA.carrier (σ ^ p ^ n)) (e : Fin f → ℕ)
    (he : ∑ n : Fin f, e n * p ^ (n : ℕ) ≠ 0) :
    ∏ n : Fin f, c n ^ e n ∈ xIdeal AA.carrier (σ ^ (∑ n : Fin f, e n * p ^ (n : ℕ))) := by sorry
