-- Prove2me | Theorems.hex_93.hex_1c.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_idOf_coe
-- name    : Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.idOf_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:35.282551+00:00
-- url     : https://prove2.me/theorems/931cd89c-40f0-56e2-ac9e-f702a35e64e2
-- title:
--   Log Abs Norm Different: id Of coe
-- statement:
--   The Log Abs Norm Different construction uses the id Of coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L27-L39

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne NumberField Formalism.FrobeniusOrbits
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent

theorem Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.idOf_coe (D : D7) (τ : D.what₂.Tau) (I : Ideal (𝓞 D.host.E)) :
    idOf D τ (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) =
      IsLocalization.coeSubmodule D.what₂.LL (I.map (RingOfIntegers.mapRingHom (embTau D τ))) := by sorry
