-- Prove2me | Theorems.hex_d9.hex_71.Thm_P2M_GlobalTheory_VacConj_inv_neg__f37058f8bfcb
-- name    : P2M_GlobalTheory_VacConj_inv_neg__f37058f8bfcb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:18.224482+00:00
-- url     : https://prove2.me/theorems/d9712d1a-9f6a-5fbc-93fd-84043dca6b6b
-- title:
--   P2 M Global Theory Vac Conj inv neg  f37058f8bfcb: P2 M Global Theory Vac Conj inv neg  f37058f8bfcb
-- statement:
--   The P2 M Global Theory Vac Conj inv neg  f37058f8bfcb construction uses the P2 M Global Theory Vac Conj inv neg  f37058f8bfcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsVacuumConjOfNegHermitianSpace.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsVacuumConjOfNegHermitianSpace.lean#L13-L20

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_bd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumConjOfNegHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacConj
variable {D : D7}

theorem P2M_GlobalTheory_VacConj_inv_neg__f37058f8bfcb {n : ℕ} (A : Matrix (Fin n) (Fin n) D.host.E) : (-A)⁻¹ = -A⁻¹ := by sorry

alias «GlobalTheory».«VacConj».«inv_neg'» := P2M_GlobalTheory_VacConj_inv_neg__f37058f8bfcb
