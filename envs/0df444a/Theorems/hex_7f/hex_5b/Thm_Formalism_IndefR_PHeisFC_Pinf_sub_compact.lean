-- Prove2me | Theorems.hex_7f.hex_5b.Thm_Formalism_IndefR_PHeisFC_Pinf_sub_compact
-- name    : Formalism.IndefR.PHeisFC.Pinf_sub_compact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:54.463713+00:00
-- url     : https://prove2.me/theorems/7f5b3fd8-3a1e-5539-842e-fda6633a95c9
-- title:
--   PHeis FC: Pinf sub compact
-- statement:
--   The PHeis FC construction uses the Pinf sub compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFCA.lean#L79-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFCA.lean#L79-L108

import Definitions.hex_9b.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_IsWeilDatum
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_84.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompactAdele
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory IsDedekindDomain NumberField Topology
open scoped RestrictedProduct Classical
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable (F : Type) [Field F] [NumberField F]

theorem Formalism.IndefR.PHeisFC.Pinf_sub_compact : ∃ K : Set (InfiniteAdeleRing F), IsCompact K ∧ Pinf F ⊆ K := by sorry
