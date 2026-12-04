-- Prove2me | Theorems.hex_c7.hex_73.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_formV_herm__a8053097d681
-- name    : P2M_Formalism_L2_PairingIndexBounds_Eq_formV_herm__a8053097d681
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:45:58.944194+00:00
-- url     : https://prove2.me/theorems/c773d5cf-e908-5be7-92aa-0b0f05bb6499
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Eq form V herm  a8053097d681: P2 M Formalism L2 Pairing Index Bounds Eq form V herm  a8053097d681
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Eq form V herm  a8053097d681 construction uses the P2 M Formalism L2 Pairing Index Bounds Eq form V herm  a8053097d681 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/NormOneUnitIdealAlt.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/NormOneUnitIdealAlt.lean#L14-L19

import Definitions.hex_30.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_Reduction
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_97.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdealAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H

theorem P2M_Formalism_L2_PairingIndexBounds_Eq_formV_herm__a8053097d681 (A : ℝ) (n : Type) [Fintype n] (N N' : ℕ) : IsHerm (Ker.formV A n N N') := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Eq».«formV_herm'» := P2M_Formalism_L2_PairingIndexBounds_Eq_formV_herm__a8053097d681
