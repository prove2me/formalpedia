-- Prove2me | Theorems.hex_6a.hex_8a.Thm_P2M_Formalism_MainNotions_LowestKTypeMultiplicity_rp___inj_ad3035925779
-- name    : P2M_Formalism_MainNotions_LowestKTypeMultiplicity_rp___inj_ad3035925779
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:02:22.664051+00:00
-- url     : https://prove2.me/theorems/6a8a2e26-be0a-56c7-8714-020a7c3371db
-- title:
--   P2 M Formalism Main Notions Lowest KType Multiplicity rp   inj ad3035925779: P2 M Formalism Main Notions Lowest KType Multiplicity rp   inj ad3035925779
-- statement:
--   The P2 M Formalism Main Notions Lowest KType Multiplicity rp   inj ad3035925779 construction uses the P2 M Formalism Main Notions Lowest KType Multiplicity rp   inj ad3035925779 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L524-L527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L524-L527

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
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem P2M_Formalism_MainNotions_LowestKTypeMultiplicity_rp___inj_ad3035925779 : Function.Injective (rp_ι k r) := by sorry

alias «Formalism».«MainNotions».«LowestKTypeMultiplicity».«rp_ι_inj» := P2M_Formalism_MainNotions_LowestKTypeMultiplicity_rp___inj_ad3035925779
