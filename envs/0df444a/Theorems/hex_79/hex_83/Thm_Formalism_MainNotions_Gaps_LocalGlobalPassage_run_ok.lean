-- Prove2me | Theorems.hex_79.hex_83.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_run_ok
-- name    : Formalism.MainNotions.Gaps.LocalGlobalPassage.run_ok
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:04:22.380139+00:00
-- url     : https://prove2.me/theorems/79836e9c-504a-51a7-8afc-27ec11f9b01e
-- title:
--   Local Global Passage: run ok
-- statement:
--   The Local Global Passage construction uses the run ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L1317-L1353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L1317-L1353

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}

theorem Formalism.MainNotions.Gaps.LocalGlobalPassage.run_ok (O : OnObj S P' c) {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} [Algebra B.KO K]
    (t : TheoremZeroData O B P) (k : Bool) (j : Bs.J) (h : (t.run k j).Concl) :
    ∃ r : HeightOneSpectrum (𝓞 B.KO) → ℝ, (∀ la, 0 ≤ r la) ∧ Summable (fun la => r la * Formalism.BasicNotions.lw B.KO la) ∧
      (∑' la, r la * Formalism.BasicNotions.lw B.KO la) ≤ (t.run k j).β ∧
      (∀ v, Submodule.span K (t.ThR k v j : Set (Fin (O.nZ j) → K)) = ⊤) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), RemOK v (O.Ms j) (t.ThR k v j) (t.ER k v j)
        ((v.asIdeal.ramificationIdx (𝓞 B.KO) : ℝ) * r (v.under (𝓞 B.KO))) := by sorry
