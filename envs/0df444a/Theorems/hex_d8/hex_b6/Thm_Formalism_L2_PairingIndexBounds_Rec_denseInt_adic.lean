-- Prove2me | Theorems.hex_d8.hex_b6.Thm_Formalism_L2_PairingIndexBounds_Rec_denseInt_adic
-- name    : Formalism.L2.PairingIndexBounds.Rec.denseInt_adic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:21.817557+00:00
-- url     : https://prove2.me/theorems/d8b690df-0aec-4b38-8502-ea501a1887e8
-- title:
--   Rec: dense Int adic
-- statement:
--   The Rec construction uses the dense Int adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/ClosureCharacterHolds.lean#L9-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/ClosureCharacterHolds.lean#L9-L39

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_96.hex_7e.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_ClosureCharacterHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open IsDedekindDomain Topology Filter
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec

theorem Formalism.L2.PairingIndexBounds.Rec.denseInt_adic {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) (w : v.adicCompletion K) (hw : Valued.v w ≤ 1) :
    w ∈ closure (Set.range fun r : R => algebraMap K (v.adicCompletion K) (algebraMap R K r)) := by sorry
