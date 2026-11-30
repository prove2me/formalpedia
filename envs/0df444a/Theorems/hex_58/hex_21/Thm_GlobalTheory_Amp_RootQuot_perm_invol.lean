-- Prove2me | Theorems.hex_58.hex_21.Thm_GlobalTheory_Amp_RootQuot_perm_invol
-- name    : GlobalTheory.Amp.RootQuot.perm_invol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:21:22.395142+00:00
-- url     : https://prove2.me/theorems/5821a30d-300f-5f37-8484-619b7bc81f74
-- title:
--   Root Quot: perm invol
-- statement:
--   The Root Quot construction uses the perm invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRootHaar.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRootHaar.lean#L32-L35

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymm
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Definitions.hex_3e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsQuotMeas
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_65.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellRep
import Definitions.hex_6f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRootHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.ThA.OrbSq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2
open scoped ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RootQuot
variable {k r : ℕ}

theorem GlobalTheory.Amp.RootQuot.perm_invol (p : C.LPt) (n : ℕ) (h : D.ptSize p = n) (a : Fin n) :
    (h ▸ D.ptPerm p : Equiv.Perm (Fin n)) ((h ▸ D.ptPerm p : Equiv.Perm (Fin n)) a) = a := by sorry
