-- Prove2me | Theorems.hex_94.hex_10.Thm_GlobalTheory_PointFlag_sizeQ_le
-- name    : GlobalTheory.PointFlag.sizeQ_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:03:35.398183+00:00
-- url     : https://prove2.me/theorems/941048b5-086f-4c9e-8343-083cb9f73e5b
-- title:
--   Point Flag: size Q le
-- statement:
--   The Point Flag construction uses the size Q le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CanonicalFlagExistsUniqueSemistable.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CanonicalFlagExistsUniqueSemistable.lean#L105-L109

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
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
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)

theorem GlobalTheory.PointFlag.sizeQ_le {A S : Submodule (𝓞 I.E) (Fin I.n → I.E)} (h : A ≤ lamX I x)
    (hS : IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) A S) (hne : S ≠ A) :
    sizeQ (bas I) (frm I x) A S ≤ largestSize (bas I) (frm I x) A := by sorry
