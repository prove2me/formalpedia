-- Prove2me | Theorems.hex_c8.hex_fd.Thm_CrystallinePoints_Pd_triv_translDiff
-- name    : CrystallinePoints.Pd.triv_translDiff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:17:18.883348+00:00
-- url     : https://prove2.me/theorems/c8fd8f3c-2f6b-5f01-8644-32ff2ebae1d7
-- title:
--   Pd: triv transl Diff
-- statement:
--   The Pd construction uses the triv transl Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/EqOneOfIsRep.lean#L170-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/EqOneOfIsRep.lean#L170-L249

import Mathlib
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineClassMemHodgeFiltrationOfCechRepZero
import Definitions.hex_27.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTriviali
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_4e.hex_40.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_EqOneOfIsRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
open GlobalTheory.Points GlobalTheory.CechKS.PrismDlog
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]

theorem CrystallinePoints.Pd.triv_translDiff [IsCommMonObj A] {L : LB A.left} (hL : L.IsLB) {v : epsR K ⟶ A} (hv : IsTangent v)
    {J : Type} (V : J → A.left.Opens) (hV : ⨆ j, V j = ⊤) (τ : J → L.ι) (hτ : ∀ j, V j ≤ L.U (τ j))
    (n : ∀ j, Γ(A.left, V j))
    (hn : ∀ j j' (P : GPt A), P.In (V j) → P.In (V j') →
      valR P.x _ (n j) - valR P.x _ (n j') = dlog L v (τ j) (τ j') P) :
    GlobalTheory.AbLaw.Triv (Out.translDiff A L v) := by sorry
