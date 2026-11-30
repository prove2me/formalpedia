-- Prove2me | Theorems.hex_5d.hex_12.Thm_LevelTowerAlt_index_split
-- name    : LevelTowerAlt.index_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:02:06.714577+00:00
-- url     : https://prove2.me/theorems/5d12fdf5-e39e-5fbc-8fc7-ab4bba71522e
-- title:
--   Level Tower Alt: index split
-- statement:
--   The Level Tower Alt construction uses the index split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L187-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L187-L222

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

theorem LevelTowerAlt.index_split (hb : LinearIndependent L (Fin.append w fun c => (q c : V)))
    (h3 : ∀ a, w a ∈ Submodule.span L (A.I : Set V))
    (h4 : ∀ x ∈ A.tor s, x ∈ Submodule.span L (Set.range w)) (hq : ∀ c, (q c : V) ∈ A.eig s) :
    (Submodule.span (𝓞 L) (Set.range (Fin.append w fun c => (q c : V)))).toAddSubgroup.relIndex
        (A.eig s).toAddSubgroup =
      (Submodule.span (𝓞 L) (Set.range w)).toAddSubgroup.relIndex (A.tor s).toAddSubgroup *
        (Submodule.span (𝓞 L) (Set.range fun c => A.f (q c))).toAddSubgroup.relIndex (A.img s).toAddSubgroup ∧
    (A.eig s).toAddSubgroup.relIndex
        (Submodule.span (𝓞 L) (Set.range (Fin.append w fun c => (q c : V)))).toAddSubgroup =
      (A.tor s).toAddSubgroup.relIndex (Submodule.span (𝓞 L) (Set.range w)).toAddSubgroup := by sorry
