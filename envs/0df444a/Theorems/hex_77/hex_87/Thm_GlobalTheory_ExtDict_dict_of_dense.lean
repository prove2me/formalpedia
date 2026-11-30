-- Prove2me | Theorems.hex_77.hex_87.Thm_GlobalTheory_ExtDict_dict_of_dense
-- name    : GlobalTheory.ExtDict.dict_of_dense
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:23:58.946672+00:00
-- url     : https://prove2.me/theorems/7787c38f-484a-4f7f-91ff-458707274a94
-- title:
--   Ext Dict: dict of dense
-- statement:
--   The Ext Dict construction uses the dict of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFixingSubgroupMaxUnramifiedOfMemLocalGalois.lean#L117-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFixingSubgroupMaxUnramifiedOfMemLocalGalois.lean#L117-L172

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict

theorem GlobalTheory.ExtDict.dict_of_dense (S : Sit) (E : S.Comparison₂) [IsTopologicalRing S.LL] [T2Space S.LL]
    (hR : Function.Injective (algebraMap S.O S.RW))
    (hDel : S.PD.p = 2 → S.W.DelF = {1})
    (hdens : ∀ A : Subgroup S.G, IsClosed (A : Set S.G) → (∀ g, S.W.resΓ g ∈ S.W.DelF → g ∈ A) →
      (∀ g, S.W.resΓ g = S.W.gamK → g ∈ A) → ∀ g, g ∈ A)
    (T Yt Z : LocLat S.G S.Qp S.LL S.O) (ι : LatHom T.L Yt.L) (π : LatHom Yt.L Z.L)
    (hs : IsSESLat (Qp := S.Qp) ι π) (yt : ↥Yt.L.T) (z : ↥Z.L.T) (e : S.W.DD Yt)
    (hz : (z : Z.V) = π.f yt) (he : E.jD Z (S.W.map π e) = (1 : S.RW) ⊗ₜ[S.O] z)
    (hδ : ∀ δ ∈ S.W.DelF, S.W.γD Yt δ e = e) (pr : ↥(S.W.wachCocyclesDelta T))
    (h1 : S.W.map ι (pr : S.W.DD T × S.W.DD T).1 = S.W.φD Yt e - e)
    (h2 : S.W.map ι (pr : S.W.DD T × S.W.DD T).2 = S.W.γD Yt S.W.gamK e - e)
    (c : ↥(latticeCocycles T.L)) (hc : ∀ g : S.G, ι.f ((c : S.G → T.V) g) = Yt.ρ g yt - yt) :
    S.W.clK T pr = Submodule.Quotient.mk c := by sorry
