-- Prove2me | Theorems.hex_82.hex_d7.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_entry_eq
-- name    : Formalism.L2.SG.RealObj.InfCut.ProductExactness.entry_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:37:58.144149+00:00
-- url     : https://prove2.me/theorems/82d785ca-3fa7-5885-a8ed-6d743c2d1b24
-- title:
--   Product Exactness: entry eq
-- statement:
--   The Product Exactness construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ZhatOfImages.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ZhatOfImages.lean#L71-L72

import Mathlib
import Definitions.hex_85.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JUMeasurableEmbedding
import Definitions.hex_19.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ZhatOfImages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.ProductExactness.entry_eq (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : A i j = (A *ᵥ Pi.single j 1) i := by sorry
