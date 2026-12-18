-- Prove2me | Theorems.hex_71.hex_0d.Thm_GlobalTheory_TwV_hatStab_of_levU
-- name    : GlobalTheory.TwV.hatStab_of_levU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:51:16.876266+00:00
-- url     : https://prove2.me/theorems/710d087f-33ca-5d88-89e5-28c638a7c98c
-- title:
--   Tw V: hat Stab of lev U
-- statement:
--   The Tw V construction uses the hat Stab of lev U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartBasePointRightTranslateByChartLevel.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartBasePointRightTranslateByChartLevel.lean#L37-L44

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
import Definitions.hex_a2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FunctionalConditionInvariantRightLevelTranslateStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartLevelBaseFrameCongrOneAtBadPrimeStatement
import Definitions.hex_87.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointFramesMoveIntegralRightTranslateStatement
import Definitions.hex_a4.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBasePointRightTranslateByChartLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}

theorem GlobalTheory.TwV.hatStab_of_levU (S : StepLevel F E σ J T f bad) (κ : S.U) : HatStab S.Lb κ.1 := by sorry
