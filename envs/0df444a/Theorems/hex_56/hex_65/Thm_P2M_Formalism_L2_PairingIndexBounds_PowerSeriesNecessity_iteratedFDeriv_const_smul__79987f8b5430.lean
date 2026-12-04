-- Prove2me | Theorems.hex_56.hex_65.Thm_P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_iteratedFDeriv_const_smul__79987f8b5430
-- name    : P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_iteratedFDeriv_const_smul__79987f8b5430
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:41.60149+00:00
-- url     : https://prove2.me/theorems/5665ca60-e4c5-5540-a91b-98d4619b2bdd
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Power Series Necessity iterated FDeriv const smul  79987f8b5430: P2 M Formalism L2 Pairing Index Bounds Power Series Necessity iterated FDeriv const smul  79987f
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Power Series Necessity iterated FDeriv const smul  79987f8b5430 construction uses the P2 M Formalism L2 Pairing Index Bounds Power Series Necessity iterated FDeriv const smul  79987f8b5430 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/IteratedFDerivConstSmul.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/IteratedFDerivConstSmul.lean#L10-L23

import Definitions.hex_d1.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_KerTh
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_7c.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_IteratedFDerivConstSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity

theorem P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_iteratedFDeriv_const_smul__79987f8b5430 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (c : ℂ) (hc : c ≠ 0) (f : E → F) (n : ℕ) :
    iteratedFDeriv ℂ n (fun y => c • f y) = c • iteratedFDeriv ℂ n f := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«PowerSeriesNecessity».«iteratedFDeriv_const_smul'» := P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_iteratedFDeriv_const_smul__79987f8b5430
