-- Prove2me | Theorems.hex_52.hex_79.Thm_Formalism_ELL_FormalGroupCubeJets_Dj_add
-- name    : Formalism.ELL.FormalGroupCubeJets.Dj_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:00:53.309137+00:00
-- url     : https://prove2.me/theorems/5279a1a2-f0e7-45dd-ab1d-0e0d855867b8
-- title:
--   Formal Group Cube Jets: Dj add
-- statement:
--   The Formal Group Cube Jets construction uses the Dj add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/JetsCube.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/JetsCube.lean#L90-L91

import Mathlib
import Definitions.hex_a9.hex_10.Def_Formalism_EllipticTorsion_JetsCube
import Definitions.hex_84.hex_13.Def_Formalism_FormalGroupLog_LogDeterminesLaw
import Definitions.hex_29.hex_15.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.FormalGroupCubeJets
open MvPowerSeries Formalism.G Formalism.G.LogCR Formalism.G.LogP
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable (F : FormalGroup (unitBall K))

theorem Formalism.ELL.FormalGroupCubeJets.Dj_add (j : Fin 3) (a b : MvPowerSeries (Fin 3) K) : Dj F j (a + b) = Dj F j a + Dj F j b := by sorry
