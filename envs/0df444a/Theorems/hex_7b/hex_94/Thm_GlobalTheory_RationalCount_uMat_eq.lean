-- Prove2me | Theorems.hex_7b.hex_94.Thm_GlobalTheory_RationalCount_uMat_eq
-- name    : GlobalTheory.RationalCount.uMat_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:27:42.415135+00:00
-- url     : https://prove2.me/theorems/7b94b08c-b57a-543d-9bd0-9c22165ef19c
-- title:
--   Rational Count: u Mat eq
-- statement:
--   The Rational Count construction uses the u Mat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TruncatedLeastLatticeSizePos.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TruncatedLeastLatticeSizePos.lean#L90-L96

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FgOfHtNeZero
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSeparated
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.RationalCount
variable (I : AutInst)

theorem GlobalTheory.RationalCount.uMat_eq (x y a : I.GA) (γ : Matrix (Fin I.n) (Fin I.n) I.E) (v : InfinitePlace I.F)
    (h : uMat (a.1 v) = (I.P v)⁻¹ * γ.map (I.φ v) * I.P v) :
    uMat ((x⁻¹ * a * y).1 v) = (I.P v * uMat (x.1 v))⁻¹ * γ.map (I.φ v) * (I.P v * uMat (y.1 v)) := by sorry
