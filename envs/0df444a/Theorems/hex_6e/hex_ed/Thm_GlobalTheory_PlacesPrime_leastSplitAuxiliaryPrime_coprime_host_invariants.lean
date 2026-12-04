-- Prove2me | Theorems.hex_6e.hex_ed.Thm_GlobalTheory_PlacesPrime_leastSplitAuxiliaryPrime_coprime_host_invariants
-- name    : GlobalTheory.PlacesPrime.leastSplitAuxiliaryPrime_coprime_host_invariants
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:05:21.375713+00:00
-- url     : https://prove2.me/theorems/6eedbfe8-d22d-514c-9851-9a4d4af28e19
-- title:
--   Places Prime: least Split Auxiliary Prime coprime host invariants
-- statement:
--   The Places Prime construction uses the least Split Auxiliary Prime coprime host invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestPlacesPrimeToLevel.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestPlacesPrimeToLevel.lean#L28-L34

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Definitions.hex_af.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPlacesPrimeToLevel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlacesPrime

theorem GlobalTheory.PlacesPrime.leastSplitAuxiliaryPrime_coprime_host_invariants (D : D7) : Nat.Coprime (q0 D) (D.host.QS * D.host.q * D.host.d * Ideal.absNorm D.host.ccK) := by sorry
