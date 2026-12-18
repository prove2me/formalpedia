-- Prove2me | Theorems.hex_b7.hex_23.Thm_GlobalTheory_Ord2_CobConj_cv_iff
-- name    : GlobalTheory.Ord2.CobConj.cv_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:14:09.473254+00:00
-- url     : https://prove2.me/theorems/b7233444-6bf8-5c05-966e-a8ce2983306a
-- title:
--   Cob Conj: cv iff
-- statement:
--   The Cob Conj construction uses the cv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryInertiaIndependent.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryInertiaIndependent.lean#L46-L46

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondIffRhoOfGoodPoint
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_14.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapPadicIntLeOne
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependent
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CobConj
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.CobConj.cv_iff {n : ℕ} {a b : Fin 2 → Qbar l} : Cv n a b ↔ Sm n (a - b) := by sorry
