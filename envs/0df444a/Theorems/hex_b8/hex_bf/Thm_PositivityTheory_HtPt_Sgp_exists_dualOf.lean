-- Prove2me | Theorems.hex_b8.hex_bf.Thm_PositivityTheory_HtPt_Sgp_exists_dualOf
-- name    : PositivityTheory.HtPt.Sgp.exists_dualOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:29:25.123155+00:00
-- url     : https://prove2.me/theorems/b8bf834c-7f89-575d-bc39-68b41bf58168
-- title:
--   Sgp: exists dual Of
-- statement:
--   The Sgp construction uses the exists dual Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDualOf.lean#L136-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDualOf.lean#L136-L163

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable {R : Type} [CommRing R]

theorem PositivityTheory.HtPt.Sgp.exists_dualOf {C : Type} [Field C] [Algebra R C] (hi : Function.Injective (algebraMap R C)) (σ : E →+* C)
    (h1 : ∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap R C).range) (h2 : ∀ k, σ (HT.dualInt E k) ∈ (algebraMap R C).range) :
    ∃ (σ' : 𝓞 E →+* R) (s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R),
      (∀ a, algebraMap R C (σ' a) = σ (a : E)) ∧ (∀ k, algebraMap R C (s k) = σ (HT.dualInt E k)) ∧ IsDualOf σ' s := by sorry
