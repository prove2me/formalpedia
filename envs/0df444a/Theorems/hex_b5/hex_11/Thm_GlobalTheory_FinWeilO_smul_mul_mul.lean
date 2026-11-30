-- Prove2me | Theorems.hex_b5.hex_11.Thm_GlobalTheory_FinWeilO_smul_mul_mul
-- name    : GlobalTheory.FinWeilO.smul_mul_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:39.178828+00:00
-- url     : https://prove2.me/theorems/b5110863-eb1a-52d2-818c-712abf7c90ff
-- title:
--   Fin Weil O: smul mul mul
-- statement:
--   The Fin Weil O construction uses the smul mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActOMemFinSub.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActOMemFinSub.lean#L136-L142

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOMemFinSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinWeilO
open GlobalTheory.SplitScalar GlobalTheory.FinWeil
variable {D : D7}
variable {S T : HSp D}

theorem GlobalTheory.FinWeilO.smul_mul_mul {A : Type} [CommRing A] {m n : ℕ} {a : A} {g k : Matrix (Fin n) (Fin n) A}
    {h : Matrix (Fin m) (Fin m) A} (h1 : g * k = 1) (hg : a • g = a • 1) (hh : a • h = a • 1)
    (u : Matrix (Fin m) (Fin n) A) : a • (h * u * k) = a • u := by sorry
