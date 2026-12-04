-- Prove2me | Theorems.hex_5c.hex_27.Thm_GlobalTheory_LocCong_qsmul_latP_le_gS
-- name    : GlobalTheory.LocCong.qsmul_latP_le_gS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:39:58.216577+00:00
-- url     : https://prove2.me/theorems/5c279277-3862-5fc1-a6c2-ea1e31273d06
-- title:
--   Loc Cong: qsmul lat P le g S
-- statement:
--   The Loc Cong construction uses the qsmul lat P le g S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitAndSmulCompletedLatticeLeAtLevelPrime.lean#L14-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitAndSmulCompletedLatticeLeAtLevelPrime.lean#L14-L109

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_d1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitAndSmulCompletedLatticeLeAtLevelPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ValuativeRel
open GlobalTheory GlobalTheory.LocCong
set_option maxHeartbeats 1000000

theorem GlobalTheory.LocCong.qsmul_latP_le_gS : ∀ (D : D7) (Z : LocDat D) (P : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.E)), ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → ∃ sg : Loc.SplitG (Z.M (below D P)).L, (Z.M (below D P)).split = some sg ∧ ∀ (Λ : LV D) (v : Vp D (below D P)), v ∈ (locH Z (below D P)).smulLat (algebraMap (D.s.atP (below D P)).Fp (D.s.atP (below D P)).Ep (sg.q : (D.s.atP (below D P)).Fp)) (lattice₂ D Z.M (below D P) Λ) → v ∈ lattice₂ D Z.M (below D P) (Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ) := by sorry
