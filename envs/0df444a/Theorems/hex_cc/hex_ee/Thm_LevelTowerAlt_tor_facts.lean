-- Prove2me | Theorems.hex_cc.hex_ee.Thm_LevelTowerAlt_tor_facts
-- name    : LevelTowerAlt.tor_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:02:19.963119+00:00
-- url     : https://prove2.me/theorems/ccee48f8-1bc9-5257-909f-06ae08df9f3a
-- title:
--   Level Tower Alt: tor facts
-- statement:
--   The Level Tower Alt construction uses the tor facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L16-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L16-L57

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
open TorPart

theorem LevelTowerAlt.tor_facts [Fintype Ψ] (hΨ : 2 * Fintype.card Ψ = Module.finrank ℚ E) {r : ℕ} {v : Fin r → V}
    (hv : IsOFamily A.ρ A.I v) (s : Ψ ⊕ Ψ) :
    LinearIndependent L (fun a => eigComp A.ρ (A.σ s) (v a)) ∧
      (∀ a, eigComp A.ρ (A.σ s) (v a) ∈ eigSp A.ρ (A.σ s)) ∧
      (∀ a, eigComp A.ρ (A.σ s) (v a) ∈ Submodule.span L (A.I : Set V)) ∧
      ∀ x ∈ A.tor s, x ∈ Submodule.span L (Set.range fun a => eigComp A.ρ (A.σ s) (v a)) := by sorry
