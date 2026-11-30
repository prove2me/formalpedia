-- Prove2me | Theorems.hex_50.hex_3c.Thm_LevelTowerAlt_rank_img
-- name    : LevelTowerAlt.rank_img
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:02:06.307113+00:00
-- url     : https://prove2.me/theorems/503cfb0c-9e35-58f7-bb7c-6c8f4cbea50f
-- title:
--   Level Tower Alt: rank img
-- statement:
--   The Level Tower Alt construction uses the rank img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L227-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L227-L253

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
variable {s : Ψ ⊕ Ψ} {r k : ℕ} {w : Fin r → V} {q : Fin k → A.Λ}

theorem LevelTowerAlt.rank_img (hli : LinearIndependent (𝓞 L) fun c => A.f (q c)) (hq : ∀ c, (q c : V) ∈ A.eig s)
    (hi : (Submodule.span (𝓞 L) (Set.range fun c => A.f (q c))).toAddSubgroup.relIndex (A.img s).toAddSubgroup ≠ 0) :
    A.Bq.rank (A.img s) = k ∧ A.Bq.degree (A.img s) =
      Real.log ((Submodule.span (𝓞 L) (Set.range fun c => A.f (q c))).toAddSubgroup.relIndex
        (A.img s).toAddSubgroup : ℕ) - (∑ ι : L →+* ℂ, Real.log (A.gramDet ι q)) / 2 := by sorry
