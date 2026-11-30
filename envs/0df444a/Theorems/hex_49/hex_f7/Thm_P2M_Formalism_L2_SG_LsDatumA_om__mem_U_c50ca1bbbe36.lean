-- Prove2me | Theorems.hex_49.hex_f7.Thm_P2M_Formalism_L2_SG_LsDatumA_om__mem_U_c50ca1bbbe36
-- name    : P2M_Formalism_L2_SG_LsDatumA_om__mem_U_c50ca1bbbe36
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:39.563667+00:00
-- url     : https://prove2.me/theorems/49f78c65-9af0-5f15-8f7f-4451002e6d4d
-- title:
--   P2 M Formalism L2 SG Ls Datum A om  mem U c50ca1bbbe36: P2 M Formalism L2 SG Ls Datum A om  mem U c50ca1bbbe36
-- statement:
--   The P2 M Formalism L2 SG Ls Datum A om  mem U c50ca1bbbe36 construction uses the P2 M Formalism L2 SG Ls Datum A om  mem U c50ca1bbbe36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACorr.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACorr.lean#L64-L67

import Mathlib
import Definitions.hex_ca.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAInj
import Definitions.hex_1d.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACorr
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

theorem P2M_Formalism_L2_SG_LsDatumA_om__mem_U_c50ca1bbbe36 (f f' : Fin (r + 1) → V) :
    H.om' f f' ∈ Submodule.span E (Set.range (Sum.elim f f')) := by sorry

alias «Formalism».«L2».«SG».«LsDatumA».«om'_mem_U» := P2M_Formalism_L2_SG_LsDatumA_om__mem_U_c50ca1bbbe36
