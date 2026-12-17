-- Prove2me | Theorems.hex_74.hex_01.Thm_GlobalTheory_StrongApproxSUProof_strongApproxSU
-- name    : GlobalTheory.StrongApproxSUProof.strongApproxSU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:46.816908+00:00
-- url     : https://prove2.me/theorems/7401a169-c440-579e-a090-d3973fb25aad
-- title:
--   Strong Approx SUProof: strong Approx SU
-- statement:
--   The Strong Approx SUProof construction uses the strong Approx SU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTailTer.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTailTer.lean#L14-L21

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_92.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlacesStatement
import Definitions.hex_aa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalPointsUnitaryGroupStatement
import Definitions.hex_a8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryFixingPlaneComplementMemClosureStatement
import Definitions.hex_15.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicPlacesStatement
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncationSpecialUnitaryMemClosureStrongApproxStatement
import Definitions.hex_4c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.StrongApproxSUProof

theorem GlobalTheory.StrongApproxSUProof.strongApproxSU : StrongApproxSU := by sorry
