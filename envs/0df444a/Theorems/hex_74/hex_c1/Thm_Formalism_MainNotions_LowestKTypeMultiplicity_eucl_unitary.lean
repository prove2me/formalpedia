-- Prove2me | Theorems.hex_74.hex_c1.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_eucl_unitary
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.eucl_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:12.538911+00:00
-- url     : https://prove2.me/theorems/74c1b7e5-d3e6-5a60-aa8e-2f01de62df09
-- title:
--   Lowest KType Multiplicity: eucl unitary
-- statement:
--   The Lowest KType Multiplicity construction uses the eucl unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2471-L2486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L2471-L2486

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S

theorem Formalism.MainNotions.LowestKTypeMultiplicity.eucl_unitary {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ) (u : Fin N → ℂ) :
    eucl (M *ᵥ u) = eucl u := by sorry
