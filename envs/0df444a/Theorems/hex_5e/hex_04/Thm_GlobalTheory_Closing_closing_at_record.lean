-- Prove2me | Theorems.hex_5e.hex_04.Thm_GlobalTheory_Closing_closing_at_record
-- name    : GlobalTheory.Closing.closing_at_record
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:35:38.114308+00:00
-- url     : https://prove2.me/theorems/5e048284-3c5e-54e2-9a15-8c5245b84eea
-- title:
--   Closing: closing at record
-- statement:
--   The Closing construction uses the closing at record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClosingAtRecord.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClosingAtRecord.lean#L11-L19

import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_de.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultVTwistedDual
import Definitions.hex_0c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotDRLOfTied
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateTwistMultiplicationIntertwines
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertia
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosingAtRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
open GlobalTheory GlobalTheory.Closing

theorem GlobalTheory.Closing.closing_at_record : ∀ D : D7, DualJumpL D.loc ∧ PotDRL D.loc ∧ PcrisTensorL D.loc ∧
    PairedCharacterCondition.tieBr (D := D) ∧ InertEq D := by sorry
