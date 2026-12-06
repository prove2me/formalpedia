-- Prove2me | Theorems.hex_55.hex_3d.Thm_GlobalTheory_MomT_ThShape_two_lifts
-- name    : GlobalTheory.MomT.ThShape.two_lifts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:15:36.52619+00:00
-- url     : https://prove2.me/theorems/553d8fca-f812-5d47-9c79-fe89a1c4030d
-- title:
--   Th Shape: two lifts
-- statement:
--   The Th Shape construction uses the two lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ThetaMovedCosetIndicatorVacuumShape.lean#L241-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ThetaMovedCosetIndicatorVacuumShape.lean#L241-L282

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 X.E))} {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}

theorem GlobalTheory.MomT.ThShape.two_lifts (hX : X.Ok) (hδ : A.δ ≠ 0) (hL : LaFacts (X.embC A.σ₀) A.δ A.d A.sc A.AA N N') (hS : ∀ P ∈ S, conjPrime₂ P ∉ S)
    {c c' D : ℕ} (hc : 0 < c) (hc' : 0 < c') (hD : 0 < D) {s t : HomE X.E a b}
    (hs : s ∈ halfAO S (per A N N') c') (ht : t ∈ halfAO S (per A N N') D)
    (h : ∀ P ∈ S, (c : X.E)⁻¹ • (t - s) ∈ localization₂ P.asIdeal (per A N N')) :
    t - s ∈ halfBO S (per A N N') c ∧ ∃ n : ℤ, coc A (-t) (t - s) = n := by sorry
