-- Prove2me | Theorems.hex_78.hex_78.Thm_CrystallineSemistableComparison_Onto_CLB_quot_etale
-- name    : CrystallineSemistableComparison.Onto.CLB.quot_etale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:26.605629+00:00
-- url     : https://prove2.me/theorems/78789760-9252-57c7-a3f2-f11727d6573f
-- title:
--   CLB: quot etale
-- statement:
--   The CLB construction uses the quot etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBGen.lean#L52-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBGen.lean#L52-L127

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_94.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.CLB

theorem CrystallineSemistableComparison.Onto.CLB.quot_etale {K B C σ : Type} [CommRing K] [CommRing B] [CommRing C] (s : K →+* B) (y : σ → B) (j0 : σ)
    (h : (MvPolynomial.eval₂Hom s y : MvPolynomial σ K →+* B).Etale) (ψ : B →+* C) (hψ : Function.Surjective ψ)
    (hk : RingHom.ker ψ = Ideal.span {y j0}) :
    (MvPolynomial.eval₂Hom (ψ.comp s) (fun j : {j // j ≠ j0} => ψ (y j)) : MvPolynomial {j // j ≠ j0} K →+* C).Etale := by sorry
