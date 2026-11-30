-- Prove2me | Theorems.hex_c0.hex_6e.Thm_P2M_Formalism_MainNotions_Gaps_MI_stdLat_isLattice__850047ddd9c3
-- name    : P2M_Formalism_MainNotions_Gaps_MI_stdLat_isLattice__850047ddd9c3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:54:40.469884+00:00
-- url     : https://prove2.me/theorems/c06e1c54-6b38-4205-8ef9-8869787dcf86
-- title:
--   P2 M Formalism Main Notions Gaps MI std Lat is Lattice  850047ddd9c3: P2 M Formalism Main Notions Gaps MI std Lat is Lattice  850047ddd9c3
-- statement:
--   The P2 M Formalism Main Notions Gaps MI std Lat is Lattice  850047ddd9c3 construction uses the P2 M Formalism Main Notions Gaps MI std Lat is Lattice  850047ddd9c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralClass.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralClass.lean#L29-L37

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_4d.hex_de.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ClassRepsDefinite
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_MainNotions_Gaps_MI_stdLat_isLattice__850047ddd9c3 (n : ℕ) : Submodule.IsLattice K (stdLat K n) := by sorry

alias «Formalism».«MainNotions».«Gaps».«MI».«stdLat_isLattice'» := P2M_Formalism_MainNotions_Gaps_MI_stdLat_isLattice__850047ddd9c3
