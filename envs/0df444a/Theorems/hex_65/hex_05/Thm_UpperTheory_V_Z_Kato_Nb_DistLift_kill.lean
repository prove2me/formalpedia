-- Prove2me | Theorems.hex_65.hex_05.Thm_UpperTheory_V_Z_Kato_Nb_DistLift_kill
-- name    : UpperTheory.V.Z.Kato.Nb.DistLift.kill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:29:00.387349+00:00
-- url     : https://prove2.me/theorems/65052814-6d2f-50ee-92da-a24430fb4bc8
-- title:
--   Dist Lift: kill
-- statement:
--   The Dist Lift construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/XiDist.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/XiDist.lean#L127-L130

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_57.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KmapComp
import Definitions.hex_c8.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SCls
import Definitions.hex_67.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_XiDist
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_df.hex_48.Thm_GlobalTheory_CatCoh_Desc_IsSec_kill
import Theorems.hex_53.hex_f8.Thm_PI_WeylForKWork_DimensionInduction_kill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Nb
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb UpperTheory.V.Z.Kato.Nb.DistLift
variable {l N M₀ : ℕ} [NeZero l] [NeZero N] [NeZero M₀] [NeZero (l * M₀)] [NeZero (N * M₀)] [NeZero (N * (l * M₀))]

theorem UpperTheory.V.Z.Kato.Nb.DistLift.kill (z : ZMod (l * M₀)) (hz : ZMod.castHom (dvd_mul_left M₀ l) (ZMod M₀) z = 0) : (l : ZMod (l * M₀)) * z = 0 := by sorry
