-- Prove2me | Theorems.hex_b8.hex_11.Thm_P2M_GlobalTheory_MomT_HalfIncl_loc_smul__46d5165bdbde
-- name    : P2M_GlobalTheory_MomT_HalfIncl_loc_smul__46d5165bdbde
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:34.321956+00:00
-- url     : https://prove2.me/theorems/b811f528-5e48-52c6-847b-7784be9d6bc2
-- title:
--   P2 M Global Theory Mom T Half Incl loc smul  46d5165bdbde: P2 M Global Theory Mom T Half Incl loc smul  46d5165bdbde
-- statement:
--   The P2 M Global Theory Mom T Half Incl loc smul  46d5165bdbde construction uses the P2 M Global Theory Mom T Half Incl loc smul  46d5165bdbde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PeriodLatticeHalfLatticeInclusionsSplitPrime.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PeriodLatticeHalfLatticeInclusionsSplitPrime.lean#L42-L45

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.HalfIncl
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W]
variable [Module E W] [IsScalarTower (𝓞 E) E W]

theorem P2M_GlobalTheory_MomT_HalfIncl_loc_smul__46d5165bdbde {Q : HeightOneSpectrum (𝓞 E)} {M : Submodule (𝓞 E) W} {x : W} {k : E}
    (hx : x ∈ localization₂ Q.asIdeal M) (r s : 𝓞 E) (hs : s ∉ Q.asIdeal) (h : (s : E) * k = (r : E)) :
    k • x ∈ localization₂ Q.asIdeal M := by sorry

alias «GlobalTheory».«MomT».«HalfIncl».«loc_smul'» := P2M_GlobalTheory_MomT_HalfIncl_loc_smul__46d5165bdbde
