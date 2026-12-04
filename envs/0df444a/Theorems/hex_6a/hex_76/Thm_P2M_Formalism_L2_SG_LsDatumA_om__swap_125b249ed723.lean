-- Prove2me | Theorems.hex_6a.hex_76.Thm_P2M_Formalism_L2_SG_LsDatumA_om__swap_125b249ed723
-- name    : P2M_Formalism_L2_SG_LsDatumA_om__swap_125b249ed723
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:04:36.437202+00:00
-- url     : https://prove2.me/theorems/6a7616d9-1fca-54dc-8835-0771ae111c1b
-- title:
--   P2 M Formalism L2 SG Ls Datum A om  swap 125b249ed723: P2 M Formalism L2 SG Ls Datum A om  swap 125b249ed723
-- statement:
--   The P2 M Formalism L2 SG Ls Datum A om  swap 125b249ed723 construction uses the P2 M Formalism L2 SG Ls Datum A om  swap 125b249ed723 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DetZhatSwapUnit.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DetZhatSwapUnit.lean#L28-L32

import Mathlib
import Definitions.hex_c7.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACR
import Definitions.hex_34.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetZhatSwapUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}

theorem P2M_Formalism_L2_SG_LsDatumA_om__swap_125b249ed723 (f f' : Fin (r + 1) → V) : H.om' f' f = H.om f f' := by sorry

alias «Formalism».«L2».«SG».«LsDatumA».«om'_swap» := P2M_Formalism_L2_SG_LsDatumA_om__swap_125b249ed723
