-- Prove2me | Theorems.hex_d5.hex_20.Thm_P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_map_comap_eq__ec8a9d336e89
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_map_comap_eq__ec8a9d336e89
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:34:53.211386+00:00
-- url     : https://prove2.me/theorems/d520694a-25f3-4007-a149-fe7b00a2ecdb
-- title:
--   P2 M Formalism L2 Global Theory Theory HLat Ops map comap eq  ec8a9d336e89: P2 M Formalism L2 Global Theory Theory HLat Ops map comap eq  ec8a9d336e89
-- statement:
--   The P2 M Formalism L2 Global Theory Theory HLat Ops map comap eq  ec8a9d336e89 construction uses the P2 M Formalism L2 Global Theory Theory HLat Ops map comap eq  ec8a9d336e89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L477-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L477-L487

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_map_comap_eq__ec8a9d336e89 {V W : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] (f : W →ₗ[K] V) (L : Submodule (𝓞 K) V) :
    (L.comap (f.restrictScalars (𝓞 K))).map (f.restrictScalars (𝓞 K)) =
      L ⊓ (LinearMap.range f).restrictScalars (𝓞 K) := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«HLatOps».«map_comap_eq'» := P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_map_comap_eq__ec8a9d336e89
