-- Prove2me | Theorems.hex_78.hex_af.Thm_SheetDecomposition_monoLines_smooth
-- name    : SheetDecomposition.monoLines_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:02:37.92259+00:00
-- url     : https://prove2.me/theorems/78af3090-6b4b-5732-bf71-c5dc7d26a357
-- title:
--   Sheet Decomposition: mono Lines smooth
-- statement:
--   The Sheet Decomposition construction uses the mono Lines smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushTest.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushTest.lean#L41-L46

import Definitions.hex_34.hex_cd.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTestA
import Definitions.hex_7c.hex_9a.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTestB
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_2a.hex_e4.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal intNum mixedDiff diffStep)

theorem SheetDecomposition.monoLines_smooth {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {J : Type} (l : J → HermLine ι)
    (hl : ∀ j, IsSmoothHerm (l j)) (m : J →₀ ℕ) (d : ℕ) (k : Fin d) : IsSmoothHerm (monoLines l m d k) := by sorry
