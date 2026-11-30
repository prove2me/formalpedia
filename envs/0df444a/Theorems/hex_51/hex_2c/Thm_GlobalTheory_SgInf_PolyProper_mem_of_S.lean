-- Prove2me | Theorems.hex_51.hex_2c.Thm_GlobalTheory_SgInf_PolyProper_mem_of_S
-- name    : GlobalTheory.SgInf.PolyProper.mem_of_S
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:23:55.620273+00:00
-- url     : https://prove2.me/theorems/512cee19-3864-4ab8-9c53-470173d3260d
-- title:
--   Poly Proper: mem of S
-- statement:
--   The Poly Proper construction uses the mem of S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRegularDoubleCosetPolynomialProperness.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRegularDoubleCosetPolynomialProperness.lean#L28-L30

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_86.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBoundStatement
import Definitions.hex_32.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFramesStatement
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselZhatInvAndRegularIffStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRegularDoubleCosetPolynomialProperness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.PolyProper
variable {k r : ℕ}

theorem GlobalTheory.SgInf.PolyProper.mem_of_S {z : Fin (2 * r + k + 1) → ℂ} {s : Mat k r} (hs : s ∈ Sset k r z) : s ∈ GG k r := by sorry
