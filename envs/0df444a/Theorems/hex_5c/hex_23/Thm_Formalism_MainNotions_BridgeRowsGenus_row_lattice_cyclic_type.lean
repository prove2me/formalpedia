-- Prove2me | Theorems.hex_5c.hex_23.Thm_Formalism_MainNotions_BridgeRowsGenus_row_lattice_cyclic_type
-- name    : Formalism.MainNotions.BridgeRowsGenus.row_lattice_cyclic_type
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:42.626042+00:00
-- url     : https://prove2.me/theorems/5c23d422-4ec7-5154-81c9-7d371d4384f6
-- title:
--   Bridge Rows Genus: row lattice cyclic type
-- statement:
--   The Bridge Rows Genus construction uses the row lattice cyclic type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfCyclic.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfCyclic.lean#L90-L96

import Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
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
open Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeRowsGenus.row_lattice_cyclic_type (D : D7) (u : D.what₂.Word) (hT : (Tu D u).Prime)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
    (Λ : LatV D) (hΛr : IsRowLat D F0 Λ) :
    IsCycT (D.sp.X 0).hT (Tu D u) (L0X D Λ (lf D F0)) := by sorry
