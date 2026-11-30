-- Prove2me | Theorems.hex_49.hex_40.Thm_P2M_Formalism_L2_PairingIndexBounds_Rec_conj_conj__d43fc80a2e35
-- name    : P2M_Formalism_L2_PairingIndexBounds_Rec_conj_conj__d43fc80a2e35
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:35:43.615751+00:00
-- url     : https://prove2.me/theorems/494027ca-035c-5d1c-925f-ca2581870209
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Rec conj conj  d43fc80a2e35: P2 M Formalism L2 Pairing Index Bounds Rec conj conj  d43fc80a2e35
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Rec conj conj  d43fc80a2e35 construction uses the P2 M Formalism L2 Pairing Index Bounds Rec conj conj  d43fc80a2e35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/Assemble.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/Assemble.lean#L13-L17

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_56.hex_57.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_CentralCharacterLocalHolds
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem P2M_Formalism_L2_PairingIndexBounds_Rec_conj_conj__d43fc80a2e35 (D : D7) (x : D.host.E) : D.host.conj (D.host.conj x) = x := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Rec».«conj_conj'» := P2M_Formalism_L2_PairingIndexBounds_Rec_conj_conj__d43fc80a2e35
