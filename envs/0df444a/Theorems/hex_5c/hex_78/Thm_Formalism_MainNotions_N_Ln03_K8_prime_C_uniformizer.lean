-- Prove2me | Theorems.hex_5c.hex_78.Thm_Formalism_MainNotions_N_Ln03_K8_prime_C_uniformizer
-- name    : Formalism.MainNotions.N.Ln03.K8.prime_C_uniformizer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:22.568725+00:00
-- url     : https://prove2.me/theorems/5c786302-4e52-5e2a-8fed-59399cd272ef
-- title:
--   K8: prime C uniformizer
-- statement:
--   The K8 construction uses the prime C uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PowerSeriesCancelBounded.lean#L25-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PowerSeriesCancelBounded.lean#L25-L51

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_9d.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PowerSeriesCancelBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.N.Ln03.K8.prime_C_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) : Prime (PowerSeries.C ϖ : PowerSeries O) := by sorry
