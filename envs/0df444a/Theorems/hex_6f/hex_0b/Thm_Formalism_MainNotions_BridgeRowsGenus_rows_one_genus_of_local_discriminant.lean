-- Prove2me | Theorems.hex_6f.hex_0b.Thm_Formalism_MainNotions_BridgeRowsGenus_rows_one_genus_of_local_discriminant
-- name    : Formalism.MainNotions.BridgeRowsGenus.rows_one_genus_of_local_discriminant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:10:09.294206+00:00
-- url     : https://prove2.me/theorems/6f0b4216-0476-5b1d-a38b-3406d0ef9443
-- title:
--   Bridge Rows Genus: rows one genus of local discriminant
-- statement:
--   The Bridge Rows Genus construction uses the rows one genus of local discriminant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfLocalDiscriminant.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfLocalDiscriminant.lean#L91-L93

import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
open Formalism.BasicNotions Formalism.MainNotions.BridgeLemma₂

theorem Formalism.MainNotions.BridgeRowsGenus.rows_one_genus_of_local_discriminant (hL : CycLocType) (hU : LocUnimod) (hS : LocSplitType) (D : D7) (u : D.what₂.Word) :
    OrthLatticesOneGenus D u := by sorry
