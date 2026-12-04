-- Prove2me | Theorems.hex_a5.hex_f2.Thm_GlobalTheory_Proof_NormalFormAtPrime_incl_iff
-- name    : GlobalTheory.Proof.NormalFormAtPrime.incl_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:12:21.094517+00:00
-- url     : https://prove2.me/theorems/a5f249a4-80c9-5439-8c4f-3b7ceaa85da1
-- title:
--   Normal Form At Prime: incl iff
-- statement:
--   The Normal Form At Prime construction uses the incl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L102-L109

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem GlobalTheory.Proof.NormalFormAtPrime.incl_iff : IndefiniteRowSideFullHecke.SandwichNormalForm.InclAt Pr R ↔ IndefiniteRowSideFullHecke.NormalFormInclusion.NFIncl X Pr R := by sorry
