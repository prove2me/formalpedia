-- Prove2me | Theorems.hex_d2.hex_f4.Thm_Formalism_MainNotions_BridgeLemVR_star_mem_locR
-- name    : Formalism.MainNotions.BridgeLemVR.star_mem_locR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T09:55:59.823606+00:00
-- url     : https://prove2.me/theorems/d2f47f96-b794-4126-9c5b-35ab0de13f0c
-- title:
--   Bridge Lem VR: star mem loc R
-- statement:
--   The Bridge Lem VR construction uses the star mem loc R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemVR.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemVR.lean#L58-L67

import Definitions.hex_be.hex_7a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsMassConstOne
import Definitions.hex_33.hex_06.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLandA
import Definitions.hex_0b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVR
import Theorems.hex_0b.hex_be.Thm_Formalism_HermitianLattices_Ext_L3_SplitA_star_mem_locR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemVR
open NumberField Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.RankOne nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.MainNotions.BridgeLemVR.star_mem_locR {p : Ideal (𝓞 K)} {x : K} (hx : x ∈ locR (K := K) p) :
    star x ∈ locR (K := K) p := by sorry
