-- Prove2me | Theorems.hex_4c.hex_5e.Thm_P2M_Formalism_L2_G_tau1P_injective__a522ec49ce5d
-- name    : P2M_Formalism_L2_G_tau1P_injective__a522ec49ce5d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:43.029272+00:00
-- url     : https://prove2.me/theorems/4c5eb650-a9ff-5d41-aaa6-38a9f5c6c2e0
-- title:
--   P2 M Formalism L2 G tau1 P injective  a522ec49ce5d: P2 M Formalism L2 G tau1 P injective  a522ec49ce5d
-- statement:
--   The P2 M Formalism L2 G tau1 P injective  a522ec49ce5d construction uses the P2 M Formalism L2 G tau1 P injective  a522ec49ce5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L44-L47

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G

theorem P2M_Formalism_L2_G_tau1P_injective__a522ec49ce5d (φ : Formalism.HC.Frame) : Function.Injective (tau1P φ) := by sorry

alias «Formalism».«L2».«G».«tau1P_injective'» := P2M_Formalism_L2_G_tau1P_injective__a522ec49ce5d
